module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.Embedding
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.Group.Negation
public import Purelib.Curves.Elliptic.Weierstrass
public import Purelib.Curves.Elliptic.GroupLaw
import Purelib.Curves.Elliptic.Associativity
public import Purelib.Curves.Elliptic.Isomorphism
import Purelib.Data.Nat.Division
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-!
# Unconditional elliptic division polynomials on 3-parameter Weierstrass curves

Defines the division-free reduced division polynomials `divPolyReduced E x n` and full division
polynomials `divPoly E P n` on any smooth 3-parameter Weierstrass curve
`Y² = X³ + b₂ X² + b₄ X + b₆` over an explicit field `K` with `(2 : K) ≠ 0`, proves their
scaling and field-embedding covariance, and proves the unconditional torsion theorem:
`Point.nsmul n P = .zero ↔ divPoly E P n = 0` for all `n : Nat` (handling `n = 0`, `2`-torsion, and
higher multiples of minimal torsion orders with zero power series).
-/

namespace Purelib.Curves.Elliptic

open Purelib.Algebra.Field (ExplicitField Embedding)

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

variable {K : Type*} [ExplicitField K]

/-! ## Bottom-up division-free reduced division polynomials -/

/-- Build the reversed table `[ψ̃_n, ψ̃_{n-1}, ..., ψ̃_0]` of reduced division polynomials at `x`
on `E` using pure structural recursion on `n` (zero divisions, works even when `y = 0`). -/
@[expose] def divPolyTable (E : WeierstrassCurve K) (x : K) : Nat → List K
  | 0 => [0]
  | 1 => [1, 0]
  | 2 => [1, 1, 0]
  | 3 => [4 * E.evalCubic x * (3 * x + E.b2) - (E.evalDeriv x) ^ 2, 1, 1, 0]
  | 4 =>
      let t3 := 4 * E.evalCubic x * (3 * x + E.b2) - (E.evalDeriv x) ^ 2
      [2 * E.evalDeriv x * t3 - 16 * (E.evalCubic x) ^ 2, t3, 1, 1, 0]
  | r + 5 =>
      let prev := divPolyTable E x (r + 4)
      let get (j : Nat) : K := prev.getD (r + 4 - j) 0
      let k := r + 5
      let m := k / 2
      let F := 4 * E.evalCubic x
      let next : K :=
        if k % 2 = 1 then
          if m % 2 = 0 then
            F ^ 2 * get (m + 2) * (get m) ^ 3 - get (m - 1) * (get (m + 1)) ^ 3
          else
            get (m + 2) * (get m) ^ 3 - F ^ 2 * get (m - 1) * (get (m + 1)) ^ 3
        else
          get m * (get (m + 2) * (get (m - 1)) ^ 2 - get (m - 2) * (get (m + 1)) ^ 2)
      next :: prev

/-- The `n`-th reduced division polynomial `ψ̃_n(E, x)` (where `ψ_{2k+1} = ψ̃_{2k+1}` and
`ψ_{2k} = (2 y) ψ̃_{2k}`). -/
@[expose] def divPolyReduced (E : WeierstrassCurve K) (x : K) (n : Nat) : K :=
  (divPolyTable E x n).headD 0

/-- The `n`-th elliptic division polynomial `ψ_n(E, P)` evaluated at `P : Point E`. -/
@[expose] def divPoly (E : WeierstrassCurve K) : Point E → Nat → K
  | .zero, _ => 0
  | .affine x y _, n =>
      if n % 2 = 0 then (2 * y) * divPolyReduced E x n else divPolyReduced E x n

private theorem divPolyTable_getD (E : WeierstrassCurve K) (x : K) :
    ∀ (n k : Nat), k ≤ n → (divPolyTable E x n).getD (n - k) 0 = divPolyReduced E x k
  | 0, k, hk => by
      have hk0 : k = 0 := by omega0
      subst hk0; rfl
  | 1, k, hk => by
      match k with
      | 0 => rfl
      | 1 => rfl
      | k + 2 => exact False.elim (by omega0)
  | 2, k, hk => by
      match k with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | k + 3 => exact False.elim (by omega0)
  | 3, k, hk => by
      match k with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | k + 4 => exact False.elim (by omega0)
  | 4, k, hk => by
      match k with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | 4 => rfl
      | k + 5 => exact False.elim (by omega0)
  | r + 5, k, hk => by
      by_cases hEq : k = r + 5
      · subst hEq
        have hSub : r + 5 - (r + 5) = 0 := by omega0
        rw [hSub]
        rfl
      · have hLt : k ≤ r + 4 := by omega0
        have hSub : r + 5 - k = (r + 4 - k) + 1 := by omega0
        rw [hSub]
        exact divPolyTable_getD E x (r + 4) k hLt

/-- `divPolyReduced E x 0 = 0`. -/
theorem divPolyReduced_zero (E : WeierstrassCurve K) (x : K) : divPolyReduced E x 0 = 0 := rfl

/-- `divPolyReduced E x 1 = 1`. -/
theorem divPolyReduced_one (E : WeierstrassCurve K) (x : K) : divPolyReduced E x 1 = 1 := rfl

/-- `divPolyReduced E x 2 = 1`. -/
theorem divPolyReduced_two (E : WeierstrassCurve K) (x : K) : divPolyReduced E x 2 = 1 := rfl

/-- `divPolyReduced E x 3 = 4 f(x)(3 x + b₂) - f'(x)²`. -/
theorem divPolyReduced_three (E : WeierstrassCurve K) (x : K) :
    divPolyReduced E x 3 = 4 * E.evalCubic x * (3 * x + E.b2) - (E.evalDeriv x) ^ 2 := rfl

/-- Expanded polynomial form of `divPolyReduced E x 3`. -/
theorem divPolyReduced_three_expanded (E : WeierstrassCurve K) (x : K) :
    divPolyReduced E x 3 =
      3 * x ^ 4 + 4 * E.b2 * x ^ 3 + 6 * E.b4 * x ^ 2 + 12 * E.b6 * x + (4 * E.b2 * E.b6 - E.b4 ^ 2) := by
  rw [divPolyReduced_three]
  unfold WeierstrassCurve.evalCubic WeierstrassCurve.evalDeriv
  ring1

/-- `divPolyReduced E x 4 = 2 f'(x) ψ̃₃ - 16 f(x)²`. -/
theorem divPolyReduced_four (E : WeierstrassCurve K) (x : K) :
    divPolyReduced E x 4 = 2 * E.evalDeriv x * divPolyReduced E x 3 - 16 * (E.evalCubic x) ^ 2 := rfl

/-- Odd recurrence for `divPolyReduced` when `m ≥ 2` and `m` is even. -/
theorem divPolyReduced_odd_even (E : WeierstrassCurve K) (x : K) {m : Nat} (hm : 2 ≤ m) (hEv : m % 2 = 0) :
    divPolyReduced E x (2 * m + 1) =
      (4 * E.evalCubic x) ^ 2 * divPolyReduced E x (m + 2) * (divPolyReduced E x m) ^ 3 -
        divPolyReduced E x (m - 1) * (divPolyReduced E x (m + 1)) ^ 3 := by
  have hk : ∃ r, 2 * m + 1 = r + 5 := ⟨2 * m - 4, by omega0⟩
  rcases hk with ⟨r, hr⟩
  have h1 : (r + 5) / 2 = m := by omega0
  have h2 : (r + 5) % 2 = 1 := by omega0
  rw [hr]
  dsimp only [divPolyReduced, divPolyTable, List.headD]
  rw [h1, h2, ite_eq_left rfl, ite_eq_left hEv]
  rw [divPolyTable_getD E x (r + 4) (m + 2) (by omega0),
    divPolyTable_getD E x (r + 4) m (by omega0),
    divPolyTable_getD E x (r + 4) (m - 1) (by omega0),
    divPolyTable_getD E x (r + 4) (m + 1) (by omega0)]
  rfl

/-- Odd recurrence for `divPolyReduced` when `m ≥ 2` and `m` is odd. -/
theorem divPolyReduced_odd_odd (E : WeierstrassCurve K) (x : K) {m : Nat} (hm : 2 ≤ m) (hOdd : m % 2 ≠ 0) :
    divPolyReduced E x (2 * m + 1) =
      divPolyReduced E x (m + 2) * (divPolyReduced E x m) ^ 3 -
        (4 * E.evalCubic x) ^ 2 * divPolyReduced E x (m - 1) * (divPolyReduced E x (m + 1)) ^ 3 := by
  have hk : ∃ r, 2 * m + 1 = r + 5 := ⟨2 * m - 4, by omega0⟩
  rcases hk with ⟨r, hr⟩
  have h1 : (r + 5) / 2 = m := by omega0
  have h2 : (r + 5) % 2 = 1 := by omega0
  rw [hr]
  dsimp only [divPolyReduced, divPolyTable, List.headD]
  rw [h1, h2, ite_eq_left rfl, ite_eq_right hOdd]
  rw [divPolyTable_getD E x (r + 4) (m + 2) (by omega0),
    divPolyTable_getD E x (r + 4) m (by omega0),
    divPolyTable_getD E x (r + 4) (m - 1) (by omega0),
    divPolyTable_getD E x (r + 4) (m + 1) (by omega0)]
  rfl

/-- Even recurrence for `divPolyReduced` when `m ≥ 3`. -/
theorem divPolyReduced_even (E : WeierstrassCurve K) (x : K) {m : Nat} (hm : 3 ≤ m) :
    divPolyReduced E x (2 * m) =
      divPolyReduced E x m *
        (divPolyReduced E x (m + 2) * (divPolyReduced E x (m - 1)) ^ 2 -
          divPolyReduced E x (m - 2) * (divPolyReduced E x (m + 1)) ^ 2) := by
  have hk : ∃ r, 2 * m = r + 5 := ⟨2 * m - 5, by omega0⟩
  rcases hk with ⟨r, hr⟩
  have h1 : (r + 5) / 2 = m := by omega0
  have h2 : (r + 5) % 2 ≠ 1 := by omega0
  rw [hr]
  dsimp only [divPolyReduced, divPolyTable, List.headD]
  rw [h1, ite_eq_right h2]
  rw [divPolyTable_getD E x (r + 4) m (by omega0),
    divPolyTable_getD E x (r + 4) (m + 2) (by omega0),
    divPolyTable_getD E x (r + 4) (m - 1) (by omega0),
    divPolyTable_getD E x (r + 4) (m - 2) (by omega0),
    divPolyTable_getD E x (r + 4) (m + 1) (by omega0)]
  rfl

/-! ## Full division polynomial recurrences and low-order formulas -/

/-- `divPoly E P 0 = 0`. -/
theorem divPoly_zero (E : WeierstrassCurve K) (P : Point E) : divPoly E P 0 = 0 := by
  cases P with
  | zero => rfl
  | affine x y _ =>
      dsimp only [divPoly]
      rw [ite_eq_left rfl, divPolyReduced_zero]; ring1

/-- `divPoly E (.affine x y h) 1 = 1`. -/
theorem divPoly_one (E : WeierstrassCurve K) {x y : K} (h : y ^ 2 = E.evalCubic x) :
    divPoly E (.affine x y h) 1 = 1 := rfl

/-- `divPoly E (.affine x y h) 2 = 2 * y`. -/
theorem divPoly_two (E : WeierstrassCurve K) {x y : K} (h : y ^ 2 = E.evalCubic x) :
    divPoly E (.affine x y h) 2 = 2 * y := by
  dsimp only [divPoly]; rw [ite_eq_left rfl, divPolyReduced_two]; ring1

/-- `divPoly E (.affine x y h) 3` equals `divPolyReduced E x 3`. -/
theorem divPoly_three (E : WeierstrassCurve K) {x y : K} (h : y ^ 2 = E.evalCubic x) :
    divPoly E (.affine x y h) 3 = divPolyReduced E x 3 := rfl

/-- `divPoly E (.affine 0 y h) 3 = 4 b₂ b₆ - b₄²`. -/
theorem divPoly_three_at_zero (E : WeierstrassCurve K) {y : K} (h : y ^ 2 = E.evalCubic 0) :
    divPoly E (.affine 0 y h) 3 = 4 * E.b2 * E.b6 - E.b4 ^ 2 := by
  rw [divPoly_three, divPolyReduced_three_expanded]; ring1

/-- `divPoly E (.affine 0 y h) 4 = 4 y (4 b₂ b₄ b₆ - b₄³ - 8 b₆²)`. -/
theorem divPoly_four_at_zero (E : WeierstrassCurve K) {y : K} (h : y ^ 2 = E.evalCubic 0) :
    divPoly E (.affine 0 y h) 4 = 4 * y * (4 * E.b2 * E.b4 * E.b6 - E.b4 ^ 3 - 8 * E.b6 ^ 2) := by
  dsimp only [divPoly]
  rw [ite_eq_left rfl, divPolyReduced_four, divPolyReduced_three_expanded]
  unfold WeierstrassCurve.evalDeriv WeierstrassCurve.evalCubic
  ring1

/-- Full odd recurrence: `ψ_{2m+1} = ψ_{m+2} ψ_m³ - ψ_{m-1} ψ_{m+1}³` for all `m ≥ 1`. -/
theorem divPoly_odd (E : WeierstrassCurve K) {x y : K} (h : y ^ 2 = E.evalCubic x)
    {m : Nat} (hm : 1 ≤ m) :
    divPoly E (.affine x y h) (2 * m + 1) =
      divPoly E (.affine x y h) (m + 2) * (divPoly E (.affine x y h) m) ^ 3 -
        divPoly E (.affine x y h) (m - 1) * (divPoly E (.affine x y h) (m + 1)) ^ 3 := by
  by_cases hm1 : m = 1
  · subst hm1
    rw [show 2 * 1 + 1 = 3 by omega0, show 1 - 1 = 0 by omega0,
      divPoly_one, divPoly_zero]
    ring1
  · have hm2 : 2 ≤ m := by omega0
    have hOdd : (2 * m + 1) % 2 ≠ 0 := by omega0
    have hF : 4 * E.evalCubic x = (2 * y) ^ 2 := by rw [← h]; ring1
    dsimp only [divPoly]
    rw [ite_eq_right hOdd]
    by_cases hEv : m % 2 = 0
    · have hEv2 : (m + 2) % 2 = 0 := by omega0
      have hOddM1 : (m - 1) % 2 ≠ 0 := by omega0
      have hOddP1 : (m + 1) % 2 ≠ 0 := by omega0
      rw [ite_eq_left hEv2, ite_eq_left hEv, ite_eq_right hOddM1, ite_eq_right hOddP1,
        divPolyReduced_odd_even E x hm2 hEv, hF]
      ring1
    · have hOdd2 : (m + 2) % 2 ≠ 0 := by omega0
      have hEvM1 : (m - 1) % 2 = 0 := by omega0
      have hEvP1 : (m + 1) % 2 = 0 := by omega0
      rw [ite_eq_right hOdd2, ite_eq_right hEv, ite_eq_left hEvM1, ite_eq_left hEvP1,
        divPolyReduced_odd_odd E x hm2 hEv, hF]
      ring1

/-- Full even recurrence: `(2 y) ψ_{2m} = ψ_m (ψ_{m+2} ψ_{m-1}² - ψ_{m-2} ψ_{m+1}²)` for `m ≥ 2`. -/
theorem divPoly_even (E : WeierstrassCurve K) {x y : K} (h : y ^ 2 = E.evalCubic x)
    {m : Nat} (hm : 2 ≤ m) :
    (2 * y) * divPoly E (.affine x y h) (2 * m) =
      divPoly E (.affine x y h) m *
        (divPoly E (.affine x y h) (m + 2) * (divPoly E (.affine x y h) (m - 1)) ^ 2 -
          divPoly E (.affine x y h) (m - 2) * (divPoly E (.affine x y h) (m + 1)) ^ 2) := by
  by_cases hm2 : m = 2
  · subst hm2
    rw [show 2 * 2 = 4 by omega0, show 2 + 2 = 4 by omega0, show 2 - 1 = 1 by omega0,
      show 2 - 2 = 0 by omega0, divPoly_two, divPoly_one, divPoly_zero]
    ring1
  · have hm3 : 3 ≤ m := by omega0
    have h2m : (2 * m) % 2 = 0 := by omega0
    dsimp only [divPoly]
    rw [ite_eq_left h2m, divPolyReduced_even E x hm3]
    by_cases hEv : m % 2 = 0
    · have hP2 : (m + 2) % 2 = 0 := by omega0
      have hM1 : (m - 1) % 2 ≠ 0 := by omega0
      have hM2 : (m - 2) % 2 = 0 := by omega0
      have hP1 : (m + 1) % 2 ≠ 0 := by omega0
      rw [ite_eq_left hEv, ite_eq_left hP2, ite_eq_right hM1, ite_eq_left hM2, ite_eq_right hP1]
      ring1
    · have hP2 : (m + 2) % 2 ≠ 0 := by omega0
      have hM1 : (m - 1) % 2 = 0 := by omega0
      have hM2 : (m - 2) % 2 ≠ 0 := by omega0
      have hP1 : (m + 1) % 2 = 0 := by omega0
      rw [ite_eq_right hEv, ite_eq_right hP2, ite_eq_left hM1, ite_eq_right hM2, ite_eq_left hP1]
      ring1

/-! ## Covariance under Weierstrass scaling and field embeddings -/

/-- Square monotonicity `1 ≤ n → 1 ≤ n²`. -/
private theorem nat_sq_ge_one {n : Nat} (h : 1 ≤ n) : 1 ≤ n ^ 2 := by
  rw [Nat.pow_two]; exact Nat.mul_le_mul h h

/-- Square monotonicity `2 ≤ n → 4 ≤ n²`. -/
private theorem nat_sq_ge_four {n : Nat} (h : 2 ≤ n) : 4 ≤ n ^ 2 := by
  rw [Nat.pow_two]; exact Nat.mul_le_mul h h

/-- Quotient-free right distributivity `(a + b) * c = a * c + b * c` on `Nat`. -/
private theorem nat_add_mul (a b : Nat) : ∀ c : Nat, (a + b) * c = a * c + b * c
  | 0 => rfl
  | c + 1 => by
      rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, nat_add_mul a b c]; omega0

/-- Quotient-free left distributivity `a * (b + c) = a * b + a * c` on `Nat`. -/
private theorem nat_mul_add (a b c : Nat) : a * (b + c) = a * b + a * c := by
  rw [Nat.mul_comm, nat_add_mul b c a, Nat.mul_comm b a, Nat.mul_comm c a]

/-- Binomial square expansion `(a + b)² = a² + 2 a b + b²` on `Nat`. -/
private theorem nat_sq_add (a b : Nat) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  rw [Nat.pow_two, Nat.pow_two, Nat.pow_two, nat_add_mul, nat_mul_add, nat_mul_add,
    Nat.mul_comm b a, Nat.mul_assoc 2 a b, Nat.two_mul (a * b)]
  omega0

/-- `(2 m)² = 4 m²` on `Nat`. -/
private theorem nat_sq_two_mul (m : Nat) : (2 * m) ^ 2 = 4 * m ^ 2 := by
  rw [Nat.pow_two, Nat.pow_two, Nat.mul_assoc 2 m (2 * m), Nat.mul_left_comm m 2 m,
    ← Nat.mul_assoc 2 2 (m * m)]

/-- `(m - 1)² + 2 m = m² + 1` for `1 ≤ m`. -/
private theorem nat_sq_sub_one {m : Nat} (h : 1 ≤ m) : (m - 1) ^ 2 + 2 * m = m ^ 2 + 1 := by
  have h1 := nat_sq_add (m - 1) 1
  rw [show m - 1 + 1 = m by omega0] at h1
  omega0

/-- `(m - 2)² + 4 m = m² + 4` for `2 ≤ m`. -/
private theorem nat_sq_sub_two {m : Nat} (h : 2 ≤ m) : (m - 2) ^ 2 + 4 * m = m ^ 2 + 4 := by
  have h2 := nat_sq_add (m - 2) 2
  rw [show m - 2 + 2 = m by omega0] at h2
  omega0

/-- Scaling covariance of reduced division polynomials. -/
theorem divPolyReduced_scale (E : WeierstrassCurve K) (u : K) (hu : u ≠ 0) (x : K) :
    ∀ B n, n ≤ B →
      divPolyReduced (E.scale u hu) (u ^ 2 * x) n =
        u ^ (if n % 2 = 0 then n ^ 2 - 4 else n ^ 2 - 1) * divPolyReduced E x n
  | 0, n, hn => by
      have hn0 : n = 0 := by omega0
      subst hn0; rw [divPolyReduced_zero, divPolyReduced_zero]; ring1
  | B + 1, n, hn => by
      have hF : (E.scale u hu).evalCubic (u ^ 2 * x) = u ^ 6 * E.evalCubic x := by
        unfold WeierstrassCurve.evalCubic WeierstrassCurve.scale; dsimp only; ring1
      have hD : (E.scale u hu).evalDeriv (u ^ 2 * x) = u ^ 4 * E.evalDeriv x := by
        unfold WeierstrassCurve.evalDeriv WeierstrassCurve.scale; dsimp only; ring1
      match n with
      | 0 => rw [divPolyReduced_zero, divPolyReduced_zero]; ring1
      | 1 =>
          rw [divPolyReduced_one, divPolyReduced_one, ite_eq_right (by omega0),
            show (1 : Nat) ^ 2 - 1 = 0 from rfl, pow_zero, one_mul]
      | 2 =>
          rw [divPolyReduced_two, divPolyReduced_two, ite_eq_left (by omega0),
            show (2 : Nat) ^ 2 - 4 = 0 from rfl, pow_zero, one_mul]
      | 3 =>
          rw [divPolyReduced_three, divPolyReduced_three, hF, hD, ite_eq_right (by omega0),
            show (3 : Nat) ^ 2 - 1 = 8 from rfl]
          dsimp only [WeierstrassCurve.scale]; ring1
      | 4 =>
          have h3 := divPolyReduced_scale E u hu x B 3 (by omega0)
          rw [ite_eq_right (by omega0), show (3 : Nat) ^ 2 - 1 = 8 from rfl] at h3
          rw [divPolyReduced_four, divPolyReduced_four, hF, hD, h3, ite_eq_left (by omega0),
            show (4 : Nat) ^ 2 - 4 = 12 from rfl]
          ring1
      | k + 5 =>
          by_cases hOdd : (k + 5) % 2 = 1
          · set m := (k + 5) / 2
            have hm2 : 2 ≤ m := by omega0
            have hEq : k + 5 = 2 * m + 1 := by omega0
            have hNotEv : (2 * m + 1) % 2 ≠ 0 := by omega0
            have ihP2 := divPolyReduced_scale E u hu x B (m + 2) (by omega0)
            have ihM := divPolyReduced_scale E u hu x B m (by omega0)
            have ihM1 := divPolyReduced_scale E u hu x B (m - 1) (by omega0)
            have ihP1 := divPolyReduced_scale E u hu x B (m + 1) (by omega0)
            have hSqP2 := nat_sq_add m 2
            have hSqP1 := nat_sq_add m 1
            have hSqM1 := nat_sq_sub_one (by omega0 : 1 ≤ m)
            have hSq2m1 : (2 * m + 1) ^ 2 = 4 * m ^ 2 + 4 * m + 1 := by
              rw [nat_sq_add (2 * m) 1, nat_sq_two_mul m]; omega0
            rw [hEq, ite_eq_right hNotEv]
            by_cases hEvM : m % 2 = 0
            · have hEvP2 : (m + 2) % 2 = 0 := by omega0
              have hOddM1 : (m - 1) % 2 ≠ 0 := by omega0
              have hOddP1 : (m + 1) % 2 ≠ 0 := by omega0
              rw [ite_eq_left hEvP2] at ihP2
              rw [ite_eq_left hEvM] at ihM
              rw [ite_eq_right hOddM1] at ihM1
              rw [ite_eq_right hOddP1] at ihP1
              rw [divPolyReduced_odd_even (E.scale u hu) (u ^ 2 * x) hm2 hEvM,
                divPolyReduced_odd_even E x hm2 hEvM, hF, ihP2, ihM, ihM1, ihP1]
              have hE1 : 12 + ((m + 2) ^ 2 - 4) + 3 * (m ^ 2 - 4) = (2 * m + 1) ^ 2 - 1 := by
                have hA := nat_sq_ge_four (by omega0 : 2 ≤ m + 2)
                have hB := nat_sq_ge_four hm2
                omega0
              have hE2 : ((m - 1) ^ 2 - 1) + 3 * ((m + 1) ^ 2 - 1) = (2 * m + 1) ^ 2 - 1 := by
                have hA := nat_sq_ge_one (by omega0 : 1 ≤ m - 1)
                have hB := nat_sq_ge_one (by omega0 : 1 ≤ m + 1)
                omega0
              calc (4 * (u ^ 6 * E.evalCubic x)) ^ 2 * (u ^ ((m + 2) ^ 2 - 4) * divPolyReduced E x (m + 2)) *
                      (u ^ (m ^ 2 - 4) * divPolyReduced E x m) ^ 3 -
                    (u ^ ((m - 1) ^ 2 - 1) * divPolyReduced E x (m - 1)) *
                      (u ^ ((m + 1) ^ 2 - 1) * divPolyReduced E x (m + 1)) ^ 3
                  = u ^ (12 + ((m + 2) ^ 2 - 4) + 3 * (m ^ 2 - 4)) *
                      ((4 * E.evalCubic x) ^ 2 * divPolyReduced E x (m + 2) * divPolyReduced E x m ^ 3) -
                    u ^ (((m - 1) ^ 2 - 1) + 3 * ((m + 1) ^ 2 - 1)) *
                      (divPolyReduced E x (m - 1) * divPolyReduced E x (m + 1) ^ 3) := by
                        rw [pow_add, pow_add, pow_add, pow_mul, pow_mul]; ring1
                _ = u ^ ((2 * m + 1) ^ 2 - 1) * _ := by rw [hE1, hE2]; ring1
            · have hOddP2 : (m + 2) % 2 ≠ 0 := by omega0
              have hEvM1 : (m - 1) % 2 = 0 := by omega0
              have hEvP1 : (m + 1) % 2 = 0 := by omega0
              rw [ite_eq_right hOddP2] at ihP2
              rw [ite_eq_right hEvM] at ihM
              rw [ite_eq_left hEvM1] at ihM1
              rw [ite_eq_left hEvP1] at ihP1
              rw [divPolyReduced_odd_odd (E.scale u hu) (u ^ 2 * x) hm2 hEvM,
                divPolyReduced_odd_odd E x hm2 hEvM, hF, ihP2, ihM, ihM1, ihP1]
              have hE1 : ((m + 2) ^ 2 - 1) + 3 * (m ^ 2 - 1) = (2 * m + 1) ^ 2 - 1 := by
                have hA := nat_sq_ge_one (by omega0 : 1 ≤ m + 2)
                have hB := nat_sq_ge_one (by omega0 : 1 ≤ m)
                omega0
              have hE2 : 12 + ((m - 1) ^ 2 - 4) + 3 * ((m + 1) ^ 2 - 4) = (2 * m + 1) ^ 2 - 1 := by
                have hm3 : m ≥ 3 := by omega0
                have hA := nat_sq_ge_four (by omega0 : 2 ≤ m - 1)
                have hB := nat_sq_ge_four (by omega0 : 2 ≤ m + 1)
                omega0
              calc (u ^ ((m + 2) ^ 2 - 1) * divPolyReduced E x (m + 2)) *
                      (u ^ (m ^ 2 - 1) * divPolyReduced E x m) ^ 3 -
                    (4 * (u ^ 6 * E.evalCubic x)) ^ 2 * (u ^ ((m - 1) ^ 2 - 4) * divPolyReduced E x (m - 1)) *
                      (u ^ ((m + 1) ^ 2 - 4) * divPolyReduced E x (m + 1)) ^ 3
                  = u ^ (((m + 2) ^ 2 - 1) + 3 * (m ^ 2 - 1)) *
                      (divPolyReduced E x (m + 2) * divPolyReduced E x m ^ 3) -
                    u ^ (12 + ((m - 1) ^ 2 - 4) + 3 * ((m + 1) ^ 2 - 4)) *
                      ((4 * E.evalCubic x) ^ 2 * divPolyReduced E x (m - 1) * divPolyReduced E x (m + 1) ^ 3) := by
                        rw [pow_add, pow_add, pow_add, pow_mul, pow_mul]; ring1
                _ = u ^ ((2 * m + 1) ^ 2 - 1) * _ := by rw [hE1, hE2]; ring1
          · set m := (k + 5) / 2
            have hm3 : 3 ≤ m := by omega0
            have hEq : k + 5 = 2 * m := by omega0
            have hEv2m : (2 * m) % 2 = 0 := by omega0
            have ihM := divPolyReduced_scale E u hu x B m (by omega0)
            have ihP2 := divPolyReduced_scale E u hu x B (m + 2) (by omega0)
            have ihM1 := divPolyReduced_scale E u hu x B (m - 1) (by omega0)
            have ihM2 := divPolyReduced_scale E u hu x B (m - 2) (by omega0)
            have ihP1 := divPolyReduced_scale E u hu x B (m + 1) (by omega0)
            have hSqP2 := nat_sq_add m 2
            have hSqP1 := nat_sq_add m 1
            have hSqM1 := nat_sq_sub_one (by omega0 : 1 ≤ m)
            have hSqM2 := nat_sq_sub_two (by omega0 : 2 ≤ m)
            have hSq2m := nat_sq_two_mul m
            rw [hEq, ite_eq_left hEv2m, divPolyReduced_even (E.scale u hu) (u ^ 2 * x) hm3,
              divPolyReduced_even E x hm3, ihM, ihP2, ihM1, ihM2, ihP1]
            by_cases hEvM : m % 2 = 0
            · have hm4 : m ≥ 4 := by omega0
              have hP2 : (m + 2) % 2 = 0 := by omega0
              have hM1 : (m - 1) % 2 ≠ 0 := by omega0
              have hM2 : (m - 2) % 2 = 0 := by omega0
              have hP1 : (m + 1) % 2 ≠ 0 := by omega0
              rw [ite_eq_left hEvM, ite_eq_left hP2, ite_eq_right hM1, ite_eq_left hM2, ite_eq_right hP1]
              have hE1 : (m ^ 2 - 4) + ((m + 2) ^ 2 - 4) + 2 * ((m - 1) ^ 2 - 1) = (2 * m) ^ 2 - 4 := by
                have hA := nat_sq_ge_four (by omega0 : 2 ≤ m)
                have hB := nat_sq_ge_four (by omega0 : 2 ≤ m + 2)
                have hC := nat_sq_ge_one (by omega0 : 1 ≤ m - 1)
                have hD := nat_sq_ge_four (by omega0 : 2 ≤ 2 * m)
                omega0
              have hE2 : (m ^ 2 - 4) + ((m - 2) ^ 2 - 4) + 2 * ((m + 1) ^ 2 - 1) = (2 * m) ^ 2 - 4 := by
                have hA := nat_sq_ge_four (by omega0 : 2 ≤ m)
                have hB := nat_sq_ge_four (by omega0 : 2 ≤ m - 2)
                have hC := nat_sq_ge_one (by omega0 : 1 ≤ m + 1)
                have hD := nat_sq_ge_four (by omega0 : 2 ≤ 2 * m)
                omega0
              calc u ^ (m ^ 2 - 4) * divPolyReduced E x m *
                    (u ^ ((m + 2) ^ 2 - 4) * divPolyReduced E x (m + 2) *
                        (u ^ ((m - 1) ^ 2 - 1) * divPolyReduced E x (m - 1)) ^ 2 -
                      u ^ ((m - 2) ^ 2 - 4) * divPolyReduced E x (m - 2) *
                        (u ^ ((m + 1) ^ 2 - 1) * divPolyReduced E x (m + 1)) ^ 2)
                  = u ^ ((m ^ 2 - 4) + ((m + 2) ^ 2 - 4) + 2 * ((m - 1) ^ 2 - 1)) *
                      (divPolyReduced E x m * (divPolyReduced E x (m + 2) * divPolyReduced E x (m - 1) ^ 2)) -
                    u ^ ((m ^ 2 - 4) + ((m - 2) ^ 2 - 4) + 2 * ((m + 1) ^ 2 - 1)) *
                      (divPolyReduced E x m * (divPolyReduced E x (m - 2) * divPolyReduced E x (m + 1) ^ 2)) := by
                        rw [pow_add, pow_add, pow_add, pow_add, pow_mul, pow_mul]; ring1
                _ = u ^ ((2 * m) ^ 2 - 4) * _ := by rw [hE1, hE2]; ring1
            · have hP2 : (m + 2) % 2 ≠ 0 := by omega0
              have hM1 : (m - 1) % 2 = 0 := by omega0
              have hM2 : (m - 2) % 2 ≠ 0 := by omega0
              have hP1 : (m + 1) % 2 = 0 := by omega0
              rw [ite_eq_right hEvM, ite_eq_right hP2, ite_eq_left hM1, ite_eq_right hM2, ite_eq_left hP1]
              have hE1 : (m ^ 2 - 1) + ((m + 2) ^ 2 - 1) + 2 * ((m - 1) ^ 2 - 4) = (2 * m) ^ 2 - 4 := by
                have hA := nat_sq_ge_one (by omega0 : 1 ≤ m)
                have hB := nat_sq_ge_one (by omega0 : 1 ≤ m + 2)
                have hC := nat_sq_ge_four (by omega0 : 2 ≤ m - 1)
                have hD := nat_sq_ge_four (by omega0 : 2 ≤ 2 * m)
                omega0
              have hE2 : (m ^ 2 - 1) + ((m - 2) ^ 2 - 1) + 2 * ((m + 1) ^ 2 - 4) = (2 * m) ^ 2 - 4 := by
                have hA := nat_sq_ge_one (by omega0 : 1 ≤ m)
                have hB := nat_sq_ge_one (by omega0 : 1 ≤ m - 2)
                have hC := nat_sq_ge_four (by omega0 : 2 ≤ m + 1)
                have hD := nat_sq_ge_four (by omega0 : 2 ≤ 2 * m)
                omega0
              calc u ^ (m ^ 2 - 1) * divPolyReduced E x m *
                    (u ^ ((m + 2) ^ 2 - 1) * divPolyReduced E x (m + 2) *
                        (u ^ ((m - 1) ^ 2 - 4) * divPolyReduced E x (m - 1)) ^ 2 -
                      u ^ ((m - 2) ^ 2 - 1) * divPolyReduced E x (m - 2) *
                        (u ^ ((m + 1) ^ 2 - 4) * divPolyReduced E x (m + 1)) ^ 2)
                  = u ^ ((m ^ 2 - 1) + ((m + 2) ^ 2 - 1) + 2 * ((m - 1) ^ 2 - 4)) *
                      (divPolyReduced E x m * (divPolyReduced E x (m + 2) * divPolyReduced E x (m - 1) ^ 2)) -
                    u ^ ((m ^ 2 - 1) + ((m - 2) ^ 2 - 1) + 2 * ((m + 1) ^ 2 - 4)) *
                      (divPolyReduced E x m * (divPolyReduced E x (m - 2) * divPolyReduced E x (m + 1) ^ 2)) := by
                        rw [pow_add, pow_add, pow_add, pow_add, pow_mul, pow_mul]; ring1
                _ = u ^ ((2 * m) ^ 2 - 4) * _ := by rw [hE1, hE2]; ring1

/-- Scaling covariance of full division polynomials: `ψ_n(E.scale u, P.scale u) = u^{n² - 1} ψ_n(E, P)`
for all `n ≥ 1`. -/
theorem divPoly_scale (E : WeierstrassCurve K) (u : K) (hu : u ≠ 0) (P : Point E)
    {n : Nat} (hn : 1 ≤ n) :
    divPoly (E.scale u hu) (P.scale u hu) n = u ^ (n ^ 2 - 1) * divPoly E P n := by
  cases P with
  | zero => dsimp only [Point.scale, divPoly]; ring1
  | affine x y h =>
      dsimp only [Point.scale, divPoly]
      have hR := divPolyReduced_scale E u hu x n n (Nat.le_refl n)
      by_cases hEv : n % 2 = 0
      · rw [ite_eq_left hEv] at hR
        rw [ite_eq_left hEv, ite_eq_left hEv, hR]
        have hGe2 : 2 ≤ n := by omega0
        have hExp : 3 + (n ^ 2 - 4) = n ^ 2 - 1 := by
          have := nat_sq_ge_four hGe2
          omega0
        calc 2 * (u ^ 3 * y) * (u ^ (n ^ 2 - 4) * divPolyReduced E x n)
            = u ^ (3 + (n ^ 2 - 4)) * (2 * y * divPolyReduced E x n) := by rw [pow_add]; ring1
          _ = u ^ (n ^ 2 - 1) * (2 * y * divPolyReduced E x n) := by rw [hExp]
      · rw [ite_eq_right hEv] at hR
        rw [ite_eq_right hEv, ite_eq_right hEv]
        exact hR

/-- Field-embedding covariance of reduced division polynomials. -/
theorem divPolyReduced_map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (E : WeierstrassCurve K) (x : K) :
    ∀ B n, n ≤ B →
      divPolyReduced (E.map φ) (φ.toFun x) n = φ.toFun (divPolyReduced E x n)
  | 0, n, hn => by
      have hn0 : n = 0 := by omega0
      subst hn0; rw [divPolyReduced_zero, divPolyReduced_zero, φ.map_zero]
  | B + 1, n, hn => by
      have hMap2 : φ.toFun (2 : K) = (2 : L) := by
        rw [show (2 : K) = 1 + 1 by ring1, φ.map_add, φ.map_one]; ring1
      have hMap3 : φ.toFun (3 : K) = (3 : L) := by
        rw [show (3 : K) = 2 + 1 by ring1, φ.map_add, hMap2, φ.map_one]; ring1
      have hMap4 : φ.toFun (4 : K) = (4 : L) := by
        rw [show (4 : K) = 2 * 2 by ring1, φ.map_mul, hMap2]; ring1
      have hMap16 : φ.toFun (16 : K) = (16 : L) := by
        rw [show (16 : K) = 4 * 4 by ring1, φ.map_mul, hMap4]; ring1
      have hPow : ∀ (a : K) (k : Nat), φ.toFun (a ^ k) = (φ.toFun a) ^ k := by
        intro a k; induction k with
        | zero => rw [pow_zero, pow_zero]; exact φ.map_one
        | succ j ih => rw [pow_succ, pow_succ, φ.map_mul, ih]
      have hF : (E.map φ).evalCubic (φ.toFun x) = φ.toFun (E.evalCubic x) := by
        unfold WeierstrassCurve.evalCubic WeierstrassCurve.map; dsimp only
        rw [φ.map_add, φ.map_add, φ.map_add, φ.map_mul, φ.map_mul, hPow x 3, hPow x 2]
      have hD : (E.map φ).evalDeriv (φ.toFun x) = φ.toFun (E.evalDeriv x) := by
        unfold WeierstrassCurve.evalDeriv WeierstrassCurve.map; dsimp only
        rw [φ.map_add, φ.map_add, φ.map_mul, φ.map_mul, φ.map_mul, hPow x 2, hMap3, hMap2]
      match n with
      | 0 => rw [divPolyReduced_zero, divPolyReduced_zero, φ.map_zero]
      | 1 => rw [divPolyReduced_one, divPolyReduced_one, φ.map_one]
      | 2 => rw [divPolyReduced_two, divPolyReduced_two, φ.map_one]
      | 3 =>
          rw [divPolyReduced_three, divPolyReduced_three, hF, hD]
          dsimp only [WeierstrassCurve.map]
          rw [φ.map_sub, φ.map_mul, φ.map_mul, φ.map_add, φ.map_mul, hPow _ 2, hMap4, hMap3]
      | 4 =>
          have h3 := divPolyReduced_map φ E x B 3 (by omega0)
          rw [divPolyReduced_four, divPolyReduced_four, hF, hD, h3,
            φ.map_sub, φ.map_mul, φ.map_mul, φ.map_mul, hPow _ 2, hMap2, hMap16]
      | k + 5 =>
          by_cases hOdd : (k + 5) % 2 = 1
          · set m := (k + 5) / 2
            have hm2 : 2 ≤ m := by omega0
            have hEq : k + 5 = 2 * m + 1 := by omega0
            have ihP2 := divPolyReduced_map φ E x B (m + 2) (by omega0)
            have ihM := divPolyReduced_map φ E x B m (by omega0)
            have ihM1 := divPolyReduced_map φ E x B (m - 1) (by omega0)
            have ihP1 := divPolyReduced_map φ E x B (m + 1) (by omega0)
            rw [hEq]
            by_cases hEvM : m % 2 = 0
            · rw [divPolyReduced_odd_even (E.map φ) (φ.toFun x) hm2 hEvM,
                divPolyReduced_odd_even E x hm2 hEvM, hF, ihP2, ihM, ihM1, ihP1,
                φ.map_sub, φ.map_mul, φ.map_mul, φ.map_mul, hPow _ 2, hPow _ 3, hPow _ 3,
                φ.map_mul, hMap4]
            · rw [divPolyReduced_odd_odd (E.map φ) (φ.toFun x) hm2 hEvM,
                divPolyReduced_odd_odd E x hm2 hEvM, hF, ihP2, ihM, ihM1, ihP1,
                φ.map_sub, φ.map_mul, φ.map_mul, φ.map_mul, hPow _ 2, hPow _ 3, hPow _ 3,
                φ.map_mul, hMap4]
          · set m := (k + 5) / 2
            have hm3 : 3 ≤ m := by omega0
            have hEq : k + 5 = 2 * m := by omega0
            have ihM := divPolyReduced_map φ E x B m (by omega0)
            have ihP2 := divPolyReduced_map φ E x B (m + 2) (by omega0)
            have ihM1 := divPolyReduced_map φ E x B (m - 1) (by omega0)
            have ihM2 := divPolyReduced_map φ E x B (m - 2) (by omega0)
            have ihP1 := divPolyReduced_map φ E x B (m + 1) (by omega0)
            rw [hEq, divPolyReduced_even (E.map φ) (φ.toFun x) hm3,
              divPolyReduced_even E x hm3, ihM, ihP2, ihM1, ihM2, ihP1,
              φ.map_mul, φ.map_sub, φ.map_mul, φ.map_mul, hPow _ 2, hPow _ 2]

/-- Field-embedding covariance of full division polynomials. -/
theorem divPoly_map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (E : WeierstrassCurve K) (P : Point E) (n : Nat) :
    divPoly (E.map φ) (P.map φ) n = φ.toFun (divPoly E P n) := by
  cases P with
  | zero => dsimp only [Point.map, divPoly]; exact φ.map_zero.symm
  | affine x y h =>
      dsimp only [Point.map, divPoly]
      have hR := divPolyReduced_map φ E x n n (Nat.le_refl n)
      by_cases hEv : n % 2 = 0
      · rw [ite_eq_left hEv, ite_eq_left hEv, hR, φ.map_mul, φ.map_mul]
        have hMap2 : φ.toFun (2 : K) = (2 : L) := by
          rw [show (2 : K) = 1 + 1 by ring1, φ.map_add, φ.map_one]; ring1
        rw [hMap2]
      · rw [ite_eq_right hEv, ite_eq_right hEv, hR]

/-! ## Case 1: 2-torsion points (`y = 0`) -/

private theorem divPolyReduced_odd_ne_zero_of_y_eq_zero (E : WeierstrassCurve K)
    {x : K} (hf : E.evalCubic x = 0) :
    ∀ B n, n ≤ B → n % 2 = 1 → divPolyReduced E x n ≠ 0
  | 0, n, hn, hOdd => False.elim (by omega0)
  | B + 1, n, hn, hOdd => by
      match n with
      | 0 => exact False.elim (by omega0)
      | 1 =>
          rw [divPolyReduced_one]
          exact fun h => E.disc_ne_zero (by rw [← one_mul (cubicDisc E.b2 E.b4 E.b6), h, zero_mul])
      | 2 => exact False.elim (by omega0)
      | 3 =>
          rw [divPolyReduced_three, hf]
          have hNeg : 4 * 0 * (3 * x + E.b2) - E.evalDeriv x ^ 2 = -(E.evalDeriv x ^ 2) := by ring1
          rw [hNeg]
          intro h0
          have hSq0 : E.evalDeriv x ^ 2 = 0 := by
            calc E.evalDeriv x ^ 2 = -(-(E.evalDeriv x ^ 2)) := by ring1
              _ = -0 := by rw [h0]
              _ = 0 := by ring1
          exact ExplicitField.square_nonzero_of_nonzero (E.evalDeriv_ne_zero_of_evalCubic_eq_zero hf) hSq0
      | 4 => exact False.elim (by omega0)
      | k + 5 =>
          set m := (k + 5) / 2
          have hm2 : 2 ≤ m := by omega0
          have hEq : k + 5 = 2 * m + 1 := by omega0
          rw [hEq]
          by_cases hEvM : m % 2 = 0
          · rw [divPolyReduced_odd_even E x hm2 hEvM, hf]
            have hSimpl : (4 * (0 : K)) ^ 2 * divPolyReduced E x (m + 2) * divPolyReduced E x m ^ 3 -
                divPolyReduced E x (m - 1) * divPolyReduced E x (m + 1) ^ 3 =
                -(divPolyReduced E x (m - 1) * divPolyReduced E x (m + 1) ^ 3) := by ring1
            rw [hSimpl]
            have h1 := divPolyReduced_odd_ne_zero_of_y_eq_zero E hf B (m - 1) (by omega0) (by omega0)
            have h2 := divPolyReduced_odd_ne_zero_of_y_eq_zero E hf B (m + 1) (by omega0) (by omega0)
            intro h0
            have hProd : divPolyReduced E x (m - 1) * divPolyReduced E x (m + 1) ^ 3 = 0 := by
              calc _ = -(-(divPolyReduced E x (m - 1) * divPolyReduced E x (m + 1) ^ 3)) := by ring1
                _ = -0 := by rw [h0]
                _ = 0 := by ring1
            exact ExplicitField.mul_ne_zero h1 (ExplicitField.pow_ne_zero_of_ne_zero h2 3) hProd
          · rw [divPolyReduced_odd_odd E x hm2 hEvM, hf]
            have hSimpl : divPolyReduced E x (m + 2) * divPolyReduced E x m ^ 3 -
                (4 * (0 : K)) ^ 2 * divPolyReduced E x (m - 1) * divPolyReduced E x (m + 1) ^ 3 =
                divPolyReduced E x (m + 2) * divPolyReduced E x m ^ 3 := by ring1
            rw [hSimpl]
            have h1 := divPolyReduced_odd_ne_zero_of_y_eq_zero E hf B (m + 2) (by omega0) (by omega0)
            have h2 := divPolyReduced_odd_ne_zero_of_y_eq_zero E hf B m (by omega0) (by omega0)
            exact ExplicitField.mul_ne_zero h1 (ExplicitField.pow_ne_zero_of_ne_zero h2 3)

private theorem nsmul_two_torsion [DecidableEq K] {E : WeierstrassCurve K}
    {x : K} (hOn : (0 : K) ^ 2 = E.evalCubic x) :
    ∀ n : Nat, Point.nsmul n (.affine x 0 hOn) =
      if n % 2 = 0 then .zero else .affine x 0 hOn
  | 0 => rfl
  | n + 1 => by
      change Point.add (Point.nsmul n (.affine x 0 hOn)) (.affine x 0 hOn) = _
      rw [nsmul_two_torsion hOn n]
      by_cases hEv : n % 2 = 0
      · have hOdd : (n + 1) % 2 ≠ 0 := by omega0
        rw [ite_eq_left hEv, ite_eq_right hOdd, Point.zero_add]
      · have hEv' : (n + 1) % 2 = 0 := by omega0
        rw [ite_eq_right hEv, ite_eq_left hEv']
        dsimp only [Point.add]
        have h00 : (0 : K) + 0 = 0 := by ring1
        rw [dite_eq_left rfl, dite_eq_left h00]

/-! ## Two elementary coordinate identities on `E` -/

/-- Secant difference identity: `(x(A + B) - x(A - B)) * (x_A - x_B)² = -4 y_A y_B`. -/
private theorem x_add_sub_diff [DecidableEq K] {E : WeierstrassCurve K}
    {xA yA xB yB xP yP xM yM : K}
    {hA : yA ^ 2 = E.evalCubic xA} {hB : yB ^ 2 = E.evalCubic xB}
    {hP : yP ^ 2 = E.evalCubic xP} {hM : yM ^ 2 = E.evalCubic xM}
    (hx : xA ≠ xB)
    (hAdd : Point.add (.affine xA yA hA) (.affine xB yB hB) = .affine xP yP hP)
    (hSub : Point.add (.affine xA yA hA) (Point.affine xB yB hB).neg = .affine xM yM hM) :
    (xP - xM) * (xA - xB) ^ 2 = -(4 * yA * yB) := by
  rcases Point.add_secant_eq hA hB hx with ⟨_, h1⟩
  have hxP : xP = ((yB - yA) / (xB - xA)) ^ 2 - E.b2 - xA - xB :=
    (Point.affine.inj (hAdd.symm.trans h1)).1
  rcases Point.add_secant_eq hA (by rw [show (-yB) ^ 2 = yB ^ 2 by ring1]; exact hB) hx with ⟨_, h2⟩
  have hxM : xM = ((-yB - yA) / (xB - xA)) ^ 2 - E.b2 - xA - xB :=
    (Point.affine.inj (hSub.symm.trans h2)).1
  have hNe : xB - xA ≠ 0 := ExplicitField.sub_ne_zero_of_ne (fun h => hx h.symm)
  have h1m : (yB - yA) / (xB - xA) * (xB - xA) = yB - yA := ExplicitField.div_mul_cancel _ hNe
  have h2m : (-yB - yA) / (xB - xA) * (xB - xA) = -yB - yA := ExplicitField.div_mul_cancel _ hNe
  rw [hxP, hxM]
  calc (((yB - yA) / (xB - xA)) ^ 2 - E.b2 - xA - xB -
          (((-yB - yA) / (xB - xA)) ^ 2 - E.b2 - xA - xB)) * (xA - xB) ^ 2
      = ((yB - yA) / (xB - xA) * (xB - xA)) ^ 2 - ((-yB - yA) / (xB - xA) * (xB - xA)) ^ 2 := by ring1
    _ = (yB - yA) ^ 2 - (-yB - yA) ^ 2 := by rw [h1m, h2m]
    _ = -(4 * yA * yB) := by ring1

/-- Doubling-secant identity:
`4 y_A² (x(2 A) - x_B) = -(x_A - x(A - B)) * (x(A + B) - x_A) * (x_A - x_B)²`. -/
private theorem x_double_sub_eq_prod [DecidableEq K] {E : WeierstrassCurve K}
    {xA yA xB yB x2 y2 xP yP xM yM : K}
    {hA : yA ^ 2 = E.evalCubic xA} {hB : yB ^ 2 = E.evalCubic xB}
    {h2 : y2 ^ 2 = E.evalCubic x2} {hP : yP ^ 2 = E.evalCubic xP} {hM : yM ^ 2 = E.evalCubic xM}
    (hx : xA ≠ xB) (hyA : yA + yA ≠ 0)
    (hDbl : Point.add (.affine xA yA hA) (.affine xA yA hA) = .affine x2 y2 h2)
    (hAdd : Point.add (.affine xA yA hA) (.affine xB yB hB) = .affine xP yP hP)
    (hSub : Point.add (.affine xA yA hA) (Point.affine xB yB hB).neg = .affine xM yM hM) :
    4 * yA ^ 2 * (x2 - xB) = -((xA - xM) * (xP - xA) * (xA - xB) ^ 2) := by
  rcases Point.add_double_eq hA hyA with ⟨_, hd⟩
  have hx2 : x2 = (E.evalDeriv xA / (2 * yA)) ^ 2 - E.b2 - 2 * xA :=
    (Point.affine.inj (hDbl.symm.trans hd)).1
  rcases Point.add_secant_eq hA hB hx with ⟨_, h1⟩
  have hxP : xP = ((yB - yA) / (xB - xA)) ^ 2 - E.b2 - xA - xB :=
    (Point.affine.inj (hAdd.symm.trans h1)).1
  rcases Point.add_secant_eq hA (by rw [show (-yB) ^ 2 = yB ^ 2 by ring1]; exact hB) hx with ⟨_, h2'⟩
  have hxM : xM = ((-yB - yA) / (xB - xA)) ^ 2 - E.b2 - xA - xB :=
    (Point.affine.inj (hSub.symm.trans h2')).1
  have hNe : xB - xA ≠ 0 := ExplicitField.sub_ne_zero_of_ne (fun h => hx h.symm)
  have h2yA : 2 * yA ≠ 0 := by
    intro h0; apply hyA; calc yA + yA = 2 * yA := by ring1
      _ = 0 := h0
  have hLam : E.evalDeriv xA / (2 * yA) * (2 * yA) = E.evalDeriv xA := ExplicitField.div_mul_cancel _ h2yA
  have h1m : (yB - yA) / (xB - xA) * (xB - xA) = yB - yA := ExplicitField.div_mul_cancel _ hNe
  have h2m : (-yB - yA) / (xB - xA) * (xB - xA) = -yB - yA := ExplicitField.div_mul_cancel _ hNe
  -- Multiply both sides by (xB - xA)^2 ≠ 0
  apply ExplicitField.eq_of_mul_eq_mul_right (ExplicitField.square_nonzero_of_nonzero hNe)
  have hLHS : 4 * yA ^ 2 * (x2 - xB) = E.evalDeriv xA ^ 2 - 4 * yA ^ 2 * (E.b2 + 2 * xA + xB) := by
    rw [hx2]
    calc 4 * yA ^ 2 * ((E.evalDeriv xA / (2 * yA)) ^ 2 - E.b2 - 2 * xA - xB)
        = (E.evalDeriv xA / (2 * yA) * (2 * yA)) ^ 2 - 4 * yA ^ 2 * (E.b2 + 2 * xA + xB) := by ring1
      _ = E.evalDeriv xA ^ 2 - 4 * yA ^ 2 * (E.b2 + 2 * xA + xB) := by rw [hLam]
  have hPM : (xP - xA) * (xB - xA) ^ 2 = (yB - yA) ^ 2 - (E.b2 + 2 * xA + xB) * (xB - xA) ^ 2 := by
    rw [hxP]
    calc (((yB - yA) / (xB - xA)) ^ 2 - E.b2 - xA - xB - xA) * (xB - xA) ^ 2
        = ((yB - yA) / (xB - xA) * (xB - xA)) ^ 2 - (E.b2 + 2 * xA + xB) * (xB - xA) ^ 2 := by ring1
      _ = _ := by rw [h1m]
  have hMM : (xM - xA) * (xB - xA) ^ 2 = (-yB - yA) ^ 2 - (E.b2 + 2 * xA + xB) * (xB - xA) ^ 2 := by
    rw [hxM]
    calc (((-yB - yA) / (xB - xA)) ^ 2 - E.b2 - xA - xB - xA) * (xB - xA) ^ 2
        = ((-yB - yA) / (xB - xA) * (xB - xA)) ^ 2 - (E.b2 + 2 * xA + xB) * (xB - xA) ^ 2 := by ring1
      _ = _ := by rw [h2m]
  have hRHS : -((xA - xM) * (xP - xA) * (xA - xB) ^ 2) * (xB - xA) ^ 2 =
      ((xM - xA) * (xB - xA) ^ 2) * ((xP - xA) * (xB - xA) ^ 2) := by ring1
  rw [hLHS, hRHS, hMM, hPM]
  -- Expand yA^2 and yB^2 via hA, hB: both sides become pure polynomial identities!
  have hProd : ((-yB - yA) ^ 2 - (E.b2 + 2 * xA + xB) * (xB - xA) ^ 2) *
        ((yB - yA) ^ 2 - (E.b2 + 2 * xA + xB) * (xB - xA) ^ 2) =
      (yB ^ 2 - yA ^ 2) ^ 2 - 2 * (yB ^ 2 + yA ^ 2) * (E.b2 + 2 * xA + xB) * (xB - xA) ^ 2 +
        (E.b2 + 2 * xA + xB) ^ 2 * (xB - xA) ^ 4 := by ring1
  rw [hProd, hA, hB]
  unfold WeierstrassCurve.evalCubic WeierstrassCurve.evalDeriv
  ring1

/-! ## Part 1: Before the first zero (`1 • P, ..., N • P` all affine) -/

/-- Predicate asserting that `1 • P, 2 • P, ..., N • P` are all affine (nonzero). -/
private def BeforeZero [DecidableEq K] {E : WeierstrassCurve K} (P : Point E) (N : Nat) : Prop :=
  ∀ k, 1 ≤ k → k ≤ N → Point.nsmul k P ≠ .zero

/-- Extract the affine coordinates of a nonzero multiple `k • P`. -/
private theorem nsmul_affine_of_ne_zero [DecidableEq K] {E : WeierstrassCurve K}
    {P : Point E} {k : Nat} (hNe : Point.nsmul k P ≠ .zero) :
    ∃ xk yk hOn, Point.nsmul k P = .affine xk yk hOn := by
  cases h : Point.nsmul k P with
  | zero => exact False.elim (hNe h)
  | affine xk yk hOn => exact ⟨xk, yk, hOn, rfl⟩

/-- If `a • P = (x_a, y_a)` and `b • P = (x_b, y_b)` with `1 ≤ b < a` and both `(a+b) • P` and
`(a-b) • P` are nonzero, then `x_a ≠ x_b`. -/
private theorem x_ne_of_nsmul [DecidableEq K] (hTwo : (2 : K) ≠ 0) {E : WeierstrassCurve K}
    {P : Point E} {a b : Nat} {xa ya xb yb : K}
    {ha : ya ^ 2 = E.evalCubic xa} {hb : yb ^ 2 = E.evalCubic xb}
    (hA : Point.nsmul a P = .affine xa ya ha)
    (hB : Point.nsmul b P = .affine xb yb hb)
    (hab : b < a)
    (hAddNe : Point.nsmul (a + b) P ≠ .zero)
    (hSubNe : Point.nsmul (a - b) P ≠ .zero) :
    xa ≠ xb := by
  intro hx
  have hSq : (ya - yb) * (ya + yb) = 0 := by
    calc (ya - yb) * (ya + yb) = ya ^ 2 - yb ^ 2 := by ring1
      _ = E.evalCubic xa - E.evalCubic xb := by rw [ha, hb]
      _ = 0 := by rw [hx]; ring1
  by_cases hSub : ya - yb = 0
  · have hy : ya = yb := by
      calc ya = (ya - yb) + yb := by ring1
        _ = 0 + yb := by rw [hSub]
        _ = yb := by ring1
    have hEq : Point.nsmul a P = Point.nsmul b P := by
      rw [hA, hB]; exact Point.affine_ext hx hy
    apply hSubNe
    have hSplit : a = (a - b) + b := by omega0
    rw [hSplit, Point.nsmul_add hTwo] at hEq
    exact (Point.add_eq_left_iff hTwo (Point.nsmul b P) (Point.nsmul (a - b) P)).mp
      (by rw [Point.add_comm]; exact hEq)
  · have hSum : ya + yb = 0 := ExplicitField.eq_zero_of_mul_eq_zero_left hSub hSq
    apply hAddNe
    rw [Point.nsmul_add hTwo, hA, hB]
    dsimp only [Point.add]
    rw [dite_eq_left hx, dite_eq_left hSum]

/-- Combined before-zero invariant at index `k` for `P = (x₁, y₁)`:
`ψ_k ≠ 0` and `(x_k - x₁) ψ_k² = -ψ_{k-1} ψ_{k+1}`. -/
private def StepInv [DecidableEq K] {E : WeierstrassCurve K}
    (x1 y1 : K) (h1 : y1 ^ 2 = E.evalCubic x1) (k : Nat) : Prop :=
  divPoly E (.affine x1 y1 h1) k ≠ 0 ∧
    ∀ xk yk hk, Point.nsmul k (.affine x1 y1 h1) = .affine xk yk hk →
      (xk - x1) * (divPoly E (.affine x1 y1 h1) k) ^ 2 =
        -(divPoly E (.affine x1 y1 h1) (k - 1) * divPoly E (.affine x1 y1 h1) (k + 1))

/-- Helper: from `StepInv` up to `k + 1`, deduce the odd evaluation formula
`ψ_{2k+1} = -(x_{k+1} - x_k) ψ_k² ψ_{k+1}²` for any `k ≥ 1` with `k P, (k+1) P` affine. -/
private theorem psi_odd_eq_x_diff [DecidableEq K] {E : WeierstrassCurve K}
    {x1 y1 : K} {h1 : y1 ^ 2 = E.evalCubic x1}
    {k : Nat} (hk : 1 ≤ k)
    (hInvK : StepInv x1 y1 h1 k) (hInvK1 : StepInv x1 y1 h1 (k + 1))
    {xk yk xk1 yk1 : K} {hkOn : yk ^ 2 = E.evalCubic xk} {hk1On : yk1 ^ 2 = E.evalCubic xk1}
    (hK : Point.nsmul k (.affine x1 y1 h1) = .affine xk yk hkOn)
    (hK1 : Point.nsmul (k + 1) (.affine x1 y1 h1) = .affine xk1 yk1 hk1On) :
    divPoly E (.affine x1 y1 h1) (2 * k + 1) =
      -((xk1 - xk) * (divPoly E (.affine x1 y1 h1) k) ^ 2 *
        (divPoly E (.affine x1 y1 h1) (k + 1)) ^ 2) := by
  have hXk := hInvK.2 xk yk hkOn hK
  have hXk1 := hInvK1.2 xk1 yk1 hk1On hK1
  rw [show k + 1 - 1 = k by omega0, show k + 1 + 1 = k + 2 by omega0] at hXk1
  rw [divPoly_odd E h1 hk]
  set pM1 := divPoly E (.affine x1 y1 h1) (k - 1)
  set p0 := divPoly E (.affine x1 y1 h1) k
  set p1 := divPoly E (.affine x1 y1 h1) (k + 1)
  set p2 := divPoly E (.affine x1 y1 h1) (k + 2)
  calc p2 * p0 ^ 3 - pM1 * p1 ^ 3
      = (p0 * p2) * p0 ^ 2 - (pM1 * p1) * p1 ^ 2 := by ring1
    _ = -((xk1 - x1) * p1 ^ 2) * p0 ^ 2 - -((xk - x1) * p0 ^ 2) * p1 ^ 2 := by
        have hA : p0 * p2 = -((xk1 - x1) * p1 ^ 2) := by
          calc p0 * p2 = -(-(p0 * p2)) := by ring1
            _ = -((xk1 - x1) * p1 ^ 2) := by rw [← hXk1]
        have hB : pM1 * p1 = -((xk - x1) * p0 ^ 2) := by
          calc pM1 * p1 = -(-(pM1 * p1)) := by ring1
            _ = -((xk - x1) * p0 ^ 2) := by rw [← hXk]
        rw [hA, hB]
    _ = -((xk1 - xk) * p0 ^ 2 * p1 ^ 2) := by ring1

/-- Helper: `ψ_4 = 2 y_2 ψ_2^4` directly from doubling `P`. -/
private theorem psi_four_eq_two_y2 [DecidableEq K] {E : WeierstrassCurve K}
    {x1 y1 x2 y2 : K} {h1 : y1 ^ 2 = E.evalCubic x1} {h2 : y2 ^ 2 = E.evalCubic x2}
    (hy1 : y1 + y1 ≠ 0)
    (hP2 : Point.nsmul 2 (.affine x1 y1 h1) = .affine x2 y2 h2) :
    divPoly E (.affine x1 y1 h1) 4 = 2 * y2 * (divPoly E (.affine x1 y1 h1) 2) ^ 4 := by
  have h2y1 : 2 * y1 ≠ 0 := by
    intro h0; apply hy1; calc y1 + y1 = 2 * y1 := by ring1
      _ = 0 := h0
  have hP2' : Point.add (.affine x1 y1 h1) (.affine x1 y1 h1) = .affine x2 y2 h2 := by
    have hStep : Point.nsmul 2 (.affine x1 y1 h1) =
        Point.add (.affine x1 y1 h1) (.affine x1 y1 h1) := rfl
    rw [← hStep]; exact hP2
  rcases Point.add_double_eq h1 hy1 with ⟨_, hd⟩
  have hInj := Point.affine.inj (hP2'.symm.trans hd)
  have hy2 := hInj.2
  have hLam : E.evalDeriv x1 / (2 * y1) * (2 * y1) = E.evalDeriv x1 :=
    ExplicitField.div_mul_cancel _ h2y1
  rw [divPoly_two, hy2]
  dsimp only [divPoly]
  rw [ite_eq_left rfl, divPolyReduced_four, divPolyReduced_three, ← h1]
  set lam := E.evalDeriv x1 / (2 * y1)
  calc 2 * y1 * (2 * E.evalDeriv x1 * (4 * y1 ^ 2 * (3 * x1 + E.b2) - E.evalDeriv x1 ^ 2) -
          16 * (y1 ^ 2) ^ 2)
      = 2 * y1 * (2 * (lam * (2 * y1)) * (4 * y1 ^ 2 * (3 * x1 + E.b2) - (lam * (2 * y1)) ^ 2) -
          16 * (y1 ^ 2) ^ 2) := by rw [hLam]
    _ = 2 * (lam * (x1 - (lam ^ 2 - E.b2 - 2 * x1)) - y1) * (2 * y1) ^ 4 := by ring1

/-- Helper: from `StepInv` at `k - 1, k, k + 1` (`k ≥ 2`), deduce `ψ_{2k} = 2 y_k ψ_k⁴`. -/
private theorem psi_even_eq_two_yk [DecidableEq K] (hTwo : (2 : K) ≠ 0) {E : WeierstrassCurve K}
    {x1 y1 : K} {h1 : y1 ^ 2 = E.evalCubic x1} (hy1 : y1 ≠ 0)
    {k : Nat} (hk : 2 ≤ k)
    (hInvM1 : StepInv x1 y1 h1 (k - 1)) (hInvK : StepInv x1 y1 h1 k) (hInvP1 : StepInv x1 y1 h1 (k + 1))
    {xm ym xk yk xp yp : K}
    {hmOn : ym ^ 2 = E.evalCubic xm} {hkOn : yk ^ 2 = E.evalCubic xk} {hpOn : yp ^ 2 = E.evalCubic xp}
    (hM : Point.nsmul (k - 1) (.affine x1 y1 h1) = .affine xm ym hmOn)
    (hK : Point.nsmul k (.affine x1 y1 h1) = .affine xk yk hkOn)
    (hP : Point.nsmul (k + 1) (.affine x1 y1 h1) = .affine xp yp hpOn) :
    divPoly E (.affine x1 y1 h1) (2 * k) = 2 * yk * (divPoly E (.affine x1 y1 h1) k) ^ 4 := by
  have h2y1 : 2 * y1 ≠ 0 := ExplicitField.mul_ne_zero hTwo hy1
  by_cases hk2 : k = 2
  · subst hk2
    exact psi_four_eq_two_y2 (by intro h0; apply h2y1; calc 2 * y1 = y1 + y1 := by ring1
      _ = 0 := h0) hK
  · have hk3 : 3 ≤ k := by omega0
    have hxNe : xk ≠ x1 := by
      have hOne : Point.nsmul 1 (.affine x1 y1 h1) = .affine x1 y1 h1 := rfl
      exact x_ne_of_nsmul hTwo hK hOne (by omega0)
        (by rw [hP]; intro h; cases h) (by rw [hM]; intro h; cases h)
    have hAdd : Point.add (.affine xk yk hkOn) (.affine x1 y1 h1) = .affine xp yp hpOn := by
      rw [← hK]; exact hP
    have hSub : Point.add (.affine xk yk hkOn) (Point.affine x1 y1 h1).neg = .affine xm ym hmOn := by
      have hStep : Point.add (Point.nsmul (k - 1) (.affine x1 y1 h1)) (.affine x1 y1 h1) =
          Point.nsmul k (.affine x1 y1 h1) := by
        have : (k - 1) + 1 = k := by omega0
        rw [← this]; rfl
      have hC := congrArg (fun S => Point.add S (Point.affine x1 y1 h1).neg) hStep
      rw [Point.add_neg_add_cancel hTwo, hM, hK] at hC
      exact hC.symm
    have hDiff := x_add_sub_diff hxNe hAdd hSub
    -- Use StepInv at k-1, k, k+1
    have hXm := hInvM1.2 xm ym hmOn hM
    have hXk := hInvK.2 xk yk hkOn hK
    have hXp := hInvP1.2 xp yp hpOn hP
    rw [show k - 1 - 1 = k - 2 by omega0, show k - 1 + 1 = k by omega0] at hXm
    rw [show k + 1 - 1 = k by omega0, show k + 1 + 1 = k + 2 by omega0] at hXp
    set pM2 := divPoly E (.affine x1 y1 h1) (k - 2)
    set pM1 := divPoly E (.affine x1 y1 h1) (k - 1)
    set p0 := divPoly E (.affine x1 y1 h1) k
    set p1 := divPoly E (.affine x1 y1 h1) (k + 1)
    set p2 := divPoly E (.affine x1 y1 h1) (k + 2)
    -- Multiply goal by (2 y1) * pM1^2 * p1^2 ≠ 0!
    have hDen : (2 * y1) * (pM1 ^ 2 * p1 ^ 2) ≠ 0 :=
      ExplicitField.mul_ne_zero h2y1
        (ExplicitField.mul_ne_zero
          (ExplicitField.square_nonzero_of_nonzero hInvM1.1)
          (ExplicitField.square_nonzero_of_nonzero hInvP1.1))
    apply ExplicitField.eq_of_mul_eq_mul_left hDen
    have hRec := divPoly_even E h1 hk
    -- (2*y1)*(pM1^2*p1^2)*ψ_{2k} = pM1^2 * p1^2 * p0 * (p2 * pM1^2 - pM2 * p1^2)
    -- Wait: LHS = (pM1^2*p1^2) * ((2*y1)*ψ_{2k})
    have hL1 : 2 * y1 * (pM1 ^ 2 * p1 ^ 2) * divPoly E (.affine x1 y1 h1) (2 * k) =
        pM1 ^ 2 * p1 ^ 2 * (p0 * (p2 * pM1 ^ 2 - pM2 * p1 ^ 2)) := by
      calc 2 * y1 * (pM1 ^ 2 * p1 ^ 2) * divPoly E (.affine x1 y1 h1) (2 * k)
          = pM1 ^ 2 * p1 ^ 2 * (2 * y1 * divPoly E (.affine x1 y1 h1) (2 * k)) := by ring1
        _ = pM1 ^ 2 * p1 ^ 2 * (p0 * (p2 * pM1 ^ 2 - pM2 * p1 ^ 2)) := by rw [hRec]
    rw [hL1]
    have hA : p0 * p2 = -((xp - x1) * p1 ^ 2) := by
      calc p0 * p2 = -(-(p0 * p2)) := by ring1
        _ = -((xp - x1) * p1 ^ 2) := by rw [← hXp]
    have hB : pM2 * p0 = -((xm - x1) * pM1 ^ 2) := by
      calc pM2 * p0 = -(-(pM2 * p0)) := by ring1
        _ = -((xm - x1) * pM1 ^ 2) := by rw [← hXm]
    have hC : pM1 * p1 = -((xk - x1) * p0 ^ 2) := by
      calc pM1 * p1 = -(-(pM1 * p1)) := by ring1
        _ = -((xk - x1) * p0 ^ 2) := by rw [← hXk]
    calc pM1 ^ 2 * p1 ^ 2 * (p0 * (p2 * pM1 ^ 2 - pM2 * p1 ^ 2))
        = (pM1 * p1) ^ 2 * ((p0 * p2) * pM1 ^ 2 - (pM2 * p0) * p1 ^ 2) := by ring1
      _ = (pM1 * p1) ^ 2 * (-((xp - x1) * p1 ^ 2) * pM1 ^ 2 - -((xm - x1) * pM1 ^ 2) * p1 ^ 2) := by
          rw [hA, hB]
      _ = -(pM1 ^ 2 * p1 ^ 2) * ((xp - xm) * (pM1 * p1) ^ 2) := by ring1
      _ = -(pM1 ^ 2 * p1 ^ 2) * ((xp - xm) * (-((xk - x1) * p0 ^ 2)) ^ 2) := by rw [hC]
      _ = -(pM1 ^ 2 * p1 ^ 2) * (((xp - xm) * (xk - x1) ^ 2) * p0 ^ 4) := by ring1
      _ = -(pM1 ^ 2 * p1 ^ 2) * (-(4 * yk * y1) * p0 ^ 4) := by rw [hDiff]
      _ = 2 * y1 * (pM1 ^ 2 * p1 ^ 2) * (2 * yk * p0 ^ 4) := by ring1

/-- Main Part 1 strong induction: if `1 • P, ..., N • P` are all affine and `y₁ ≠ 0`, then
`StepInv` holds for every `1 ≤ m ≤ N`. -/
private theorem beforeZero_stepInv [DecidableEq K] (hTwo : (2 : K) ≠ 0) {E : WeierstrassCurve K}
    {x1 y1 : K} {h1 : y1 ^ 2 = E.evalCubic x1} (hy1 : y1 ≠ 0) {N : Nat}
    (hBZ : BeforeZero (.affine x1 y1 h1) N) :
    ∀ B m, m ≤ B → 1 ≤ m → m ≤ N → StepInv x1 y1 h1 m
  | 0, m, hmB, hm1, _ => False.elim (by omega0)
  | B + 1, m, hmB, hm1, hmN => by
      have h2y1 : 2 * y1 ≠ 0 := ExplicitField.mul_ne_zero hTwo hy1
      have hy1Sum : y1 + y1 ≠ 0 := by
        intro h0; apply h2y1; calc 2 * y1 = y1 + y1 := by ring1
          _ = 0 := h0
      match m with
      | 0 => exact False.elim (by omega0)
      | 1 =>
          refine ⟨?_, ?_⟩
          · rw [divPoly_one]
            exact fun h => E.disc_ne_zero (by rw [← one_mul (cubicDisc E.b2 E.b4 E.b6), h, zero_mul])
          · intro xk yk hk hEq
            have hxEq : xk = x1 := (Point.affine.inj hEq).1.symm
            rw [hxEq, divPoly_zero]; ring1
      | 2 =>
          refine ⟨?_, ?_⟩
          · rw [divPoly_two]; exact h2y1
          · intro x2 y2 h2 hP2
            rw [divPoly_two, divPoly_one, divPoly_three, divPolyReduced_three]
            have hP2' : Point.add (.affine x1 y1 h1) (.affine x1 y1 h1) = .affine x2 y2 h2 := hP2
            rcases Point.add_double_eq h1 hy1Sum with ⟨_, hd⟩
            have hx2 : x2 = (E.evalDeriv x1 / (2 * y1)) ^ 2 - E.b2 - 2 * x1 :=
              (Point.affine.inj (hP2'.symm.trans hd)).1
            have hLam : E.evalDeriv x1 / (2 * y1) * (2 * y1) = E.evalDeriv x1 :=
              ExplicitField.div_mul_cancel _ h2y1
            rw [hx2, ← h1]
            calc ((E.evalDeriv x1 / (2 * y1)) ^ 2 - E.b2 - 2 * x1 - x1) * (2 * y1) ^ 2
                = (E.evalDeriv x1 / (2 * y1) * (2 * y1)) ^ 2 - 4 * y1 ^ 2 * (3 * x1 + E.b2) := by ring1
              _ = E.evalDeriv x1 ^ 2 - 4 * y1 ^ 2 * (3 * x1 + E.b2) := by rw [hLam]
              _ = -(1 * (4 * y1 ^ 2 * (3 * x1 + E.b2) - E.evalDeriv x1 ^ 2)) := by ring1
      | 3 =>
          have ih2 := beforeZero_stepInv hTwo hy1 hBZ B 2 (by omega0) (by omega0) (by omega0)
          rcases nsmul_affine_of_ne_zero (hBZ 2 (by omega0) (by omega0)) with ⟨x2, y2, h2, hP2⟩
          rcases nsmul_affine_of_ne_zero (hBZ 3 (by omega0) (by omega0)) with ⟨x3, y3, h3, hP3⟩
          have hx21 : x2 ≠ x1 :=
            x_ne_of_nsmul hTwo hP2 (rfl : Point.nsmul 1 _ = _) (by omega0)
              (by rw [hP3]; intro h; cases h) (by intro h; cases h)
          have hPsi3Eq : divPoly E (.affine x1 y1 h1) 3 =
              -((x2 - x1) * (divPoly E (.affine x1 y1 h1) 2) ^ 2) := by
            have hX2 := ih2.2 x2 y2 h2 hP2
            rw [divPoly_one] at hX2
            calc divPoly E (.affine x1 y1 h1) 3 = -(-(1 * divPoly E (.affine x1 y1 h1) 3)) := by ring1
              _ = -((x2 - x1) * divPoly E (.affine x1 y1 h1) 2 ^ 2) := by rw [← hX2]
          have hPsi3Ne : divPoly E (.affine x1 y1 h1) 3 ≠ 0 := by
            rw [hPsi3Eq]
            intro h0
            have hProd : (x2 - x1) * divPoly E (.affine x1 y1 h1) 2 ^ 2 = 0 := by
              calc _ = -(-((x2 - x1) * divPoly E (.affine x1 y1 h1) 2 ^ 2)) := by ring1
                _ = -0 := by rw [h0]
                _ = 0 := by ring1
            exact ExplicitField.mul_ne_zero (ExplicitField.sub_ne_zero_of_ne hx21)
              (ExplicitField.square_nonzero_of_nonzero ih2.1) hProd
          refine ⟨hPsi3Ne, ?_⟩
          intro x3' y3' h3' hP3'
          have hEq3 := Point.affine.inj (hP3'.symm.trans hP3)
          rw [hEq3.1]
          have hPsi4 := psi_four_eq_two_y2 hy1Sum hP2
          have hAdd : Point.add (.affine x2 y2 h2) (.affine x1 y1 h1) = .affine x3 y3 h3 := by
            rw [← hP2]; exact hP3
          have hSub : Point.add (.affine x2 y2 h2) (Point.affine x1 y1 h1).neg = .affine x1 y1 h1 := by
            have hStep : Point.add (.affine x1 y1 h1) (.affine x1 y1 h1) = .affine x2 y2 h2 := hP2
            have hC := congrArg (fun S => Point.add S (Point.affine x1 y1 h1).neg) hStep
            rw [Point.add_neg_add_cancel hTwo] at hC
            exact hC.symm
          have hDiff := x_add_sub_diff hx21 hAdd hSub
          rw [hPsi3Eq, hPsi4, divPoly_two]
          calc (x3 - x1) * (-((x2 - x1) * (2 * y1) ^ 2)) ^ 2
              = ((x3 - x1) * (x2 - x1) ^ 2) * (2 * y1) ^ 4 := by ring1
            _ = -(4 * y2 * y1) * (2 * y1) ^ 4 := by rw [hDiff]
            _ = -(2 * y1 * (2 * y2 * (2 * y1) ^ 4)) := by ring1
      | r + 4 =>
          by_cases hEv : (r + 4) % 2 = 0
          · -- Even case m = 2*k (k ≥ 2)
            set k := (r + 4) / 2
            have hk2 : 2 ≤ k := by omega0
            have hEq : r + 4 = 2 * k := by omega0
            rw [hEq]
            have ihM1 := beforeZero_stepInv hTwo hy1 hBZ B (k - 1) (by omega0) (by omega0) (by omega0)
            have ihK := beforeZero_stepInv hTwo hy1 hBZ B k (by omega0) (by omega0) (by omega0)
            have ihP1 := beforeZero_stepInv hTwo hy1 hBZ B (k + 1) (by omega0) (by omega0) (by omega0)
            rcases nsmul_affine_of_ne_zero (hBZ (k - 1) (by omega0) (by omega0)) with ⟨xm, ym, hmOn, hM⟩
            rcases nsmul_affine_of_ne_zero (hBZ k (by omega0) (by omega0)) with ⟨xk, yk, hkOn, hK⟩
            rcases nsmul_affine_of_ne_zero (hBZ (k + 1) (by omega0) (by omega0)) with ⟨xp, yp, hpOn, hP⟩
            rcases nsmul_affine_of_ne_zero (hBZ (2 * k) (by omega0) (by omega0)) with ⟨x2k, y2k, h2kOn, h2K⟩
            have hPsi2k := psi_even_eq_two_yk hTwo hy1 hk2 ihM1 ihK ihP1 hM hK hP
            have hykSum : yk + yk ≠ 0 := by
              intro h0
              apply hBZ (2 * k) (by omega0) (by omega0)
              have hSplit : 2 * k = k + k := by omega0
              rw [hSplit, Point.nsmul_add hTwo, hK]
              dsimp only [Point.add]
              rw [dite_eq_left rfl, dite_eq_left h0]
            have h2yk : 2 * yk ≠ 0 := by
              intro h0; apply hykSum; calc yk + yk = 2 * yk := by ring1
                _ = 0 := h0
            have hPsi2kNe : divPoly E (.affine x1 y1 h1) (2 * k) ≠ 0 := by
              rw [hPsi2k]
              exact ExplicitField.mul_ne_zero h2yk (ExplicitField.pow_ne_zero_of_ne_zero ihK.1 4)
            refine ⟨hPsi2kNe, ?_⟩
            intro x2k' y2k' h2kOn' h2K'
            rw [(Point.affine.inj (h2K'.symm.trans h2K)).1]
            have hPsiOddM := psi_odd_eq_x_diff (by omega0 : 1 ≤ k - 1) ihM1
              (by rwa [show k - 1 + 1 = k by omega0]) hM (by rwa [show k - 1 + 1 = k by omega0])
            rw [show 2 * (k - 1) + 1 = 2 * k - 1 by omega0, show k - 1 + 1 = k by omega0] at hPsiOddM
            have hPsiOddP := psi_odd_eq_x_diff (by omega0 : 1 ≤ k) ihK ihP1 hK hP
            have hXk := ihK.2 xk yk hkOn hK
            have hxNe : xk ≠ x1 :=
              x_ne_of_nsmul hTwo hK (rfl : Point.nsmul 1 _ = _) (by omega0)
                (by rw [hP]; intro h; cases h) (by rw [hM]; intro h; cases h)
            have hDbl : Point.add (.affine xk yk hkOn) (.affine xk yk hkOn) = .affine x2k y2k h2kOn := by
              have hSp : 2 * k = k + k := by omega0
              rw [hSp, Point.nsmul_add hTwo, hK] at h2K
              exact h2K
            have hAdd : Point.add (.affine xk yk hkOn) (.affine x1 y1 h1) = .affine xp yp hpOn := by
              rw [← hK]; exact hP
            have hSub : Point.add (.affine xk yk hkOn) (Point.affine x1 y1 h1).neg = .affine xm ym hmOn := by
              have hStep : Point.add (Point.nsmul (k - 1) (.affine x1 y1 h1)) (.affine x1 y1 h1) =
                  Point.nsmul k (.affine x1 y1 h1) := by
                have : (k - 1) + 1 = k := by omega0
                rw [← this]; rfl
              have hC := congrArg (fun S => Point.add S (Point.affine x1 y1 h1).neg) hStep
              rw [Point.add_neg_add_cancel hTwo, hM, hK] at hC
              exact hC.symm
            have hProd := x_double_sub_eq_prod hxNe hykSum hDbl hAdd hSub
            rw [hPsi2k, hPsiOddM, hPsiOddP]
            set pM1 := divPoly E (.affine x1 y1 h1) (k - 1)
            set p0 := divPoly E (.affine x1 y1 h1) k
            set p1 := divPoly E (.affine x1 y1 h1) (k + 1)
            have hPM : pM1 * p1 = -((xk - x1) * p0 ^ 2) := by
              calc pM1 * p1 = -(-(pM1 * p1)) := by ring1
                _ = -((xk - x1) * p0 ^ 2) := by rw [← hXk]
            calc (x2k - x1) * (2 * yk * p0 ^ 4) ^ 2
                = (4 * yk ^ 2 * (x2k - x1)) * p0 ^ 8 := by ring1
              _ = -((xk - xm) * (xp - xk) * (xk - x1) ^ 2) * p0 ^ 8 := by rw [hProd]
              _ = -((xk - xm) * (xp - xk) * (-((xk - x1) * p0 ^ 2)) ^ 2 * p0 ^ 4) := by ring1
              _ = -((xk - xm) * (xp - xk) * (pM1 * p1) ^ 2 * p0 ^ 4) := by rw [← hPM]
              _ = -(-((xk - xm) * pM1 ^ 2 * p0 ^ 2) * -((xp - xk) * p0 ^ 2 * p1 ^ 2)) := by ring1
          · -- Odd case m = 2*k - 1 ≥ 5 (so k ≥ 3)
            set k := (r + 5) / 2
            have hk3 : 3 ≤ k := by omega0
            have hEq : r + 4 = 2 * k - 1 := by omega0
            rw [hEq]
            have ihM2 := beforeZero_stepInv hTwo hy1 hBZ B (k - 2) (by omega0) (by omega0) (by omega0)
            have ihM1 := beforeZero_stepInv hTwo hy1 hBZ B (k - 1) (by omega0) (by omega0) (by omega0)
            have ihK := beforeZero_stepInv hTwo hy1 hBZ B k (by omega0) (by omega0) (by omega0)
            have ihP1 := beforeZero_stepInv hTwo hy1 hBZ B (k + 1) (by omega0) (by omega0) (by omega0)
            rcases nsmul_affine_of_ne_zero (hBZ (k - 2) (by omega0) (by omega0)) with ⟨xm2, ym2, hm2On, hM2⟩
            rcases nsmul_affine_of_ne_zero (hBZ (k - 1) (by omega0) (by omega0)) with ⟨xm, ym, hmOn, hM⟩
            rcases nsmul_affine_of_ne_zero (hBZ k (by omega0) (by omega0)) with ⟨xk, yk, hkOn, hK⟩
            rcases nsmul_affine_of_ne_zero (hBZ (k + 1) (by omega0) (by omega0)) with ⟨xp, yp, hpOn, hP⟩
            rcases nsmul_affine_of_ne_zero (hBZ (2 * k - 1) (by omega0) (by omega0)) with ⟨xOdd, yOdd, hOddOn, hOdd⟩
            have hPsiOdd := psi_odd_eq_x_diff (by omega0 : 1 ≤ k - 1) ihM1
              (by rwa [show k - 1 + 1 = k by omega0]) hM (by rwa [show k - 1 + 1 = k by omega0])
            rw [show 2 * (k - 1) + 1 = 2 * k - 1 by omega0, show k - 1 + 1 = k by omega0] at hPsiOdd
            have hxNe : xk ≠ xm :=
              x_ne_of_nsmul hTwo hK hM (by omega0)
                (by rw [show k + (k - 1) = 2 * k - 1 by omega0, hOdd]; intro h; cases h)
                (by rw [show k - (k - 1) = 1 by omega0]; intro h; cases h)
            have hPsiOddNe : divPoly E (.affine x1 y1 h1) (2 * k - 1) ≠ 0 := by
              rw [hPsiOdd]
              intro h0
              have hProd : (xk - xm) * divPoly E (.affine x1 y1 h1) (k - 1) ^ 2 *
                  divPoly E (.affine x1 y1 h1) k ^ 2 = 0 := by
                calc _ = -(-((xk - xm) * divPoly E (.affine x1 y1 h1) (k - 1) ^ 2 *
                        divPoly E (.affine x1 y1 h1) k ^ 2)) := by ring1
                  _ = -0 := by rw [h0]
                  _ = 0 := by ring1
              exact ExplicitField.mul_ne_zero
                (ExplicitField.mul_ne_zero (ExplicitField.sub_ne_zero_of_ne hxNe)
                  (ExplicitField.square_nonzero_of_nonzero ihM1.1))
                (ExplicitField.square_nonzero_of_nonzero ihK.1) hProd
            refine ⟨hPsiOddNe, ?_⟩
            intro xOdd' yOdd' hOddOn' hOdd'
            rw [(Point.affine.inj (hOdd'.symm.trans hOdd)).1]
            rw [show 2 * k - 1 - 1 = 2 * (k - 1) by omega0, show 2 * k - 1 + 1 = 2 * k by omega0]
            have hPsiEvenM := psi_even_eq_two_yk hTwo hy1 (by omega0 : 2 ≤ k - 1)
              (by rwa [show k - 1 - 1 = k - 2 by omega0]) ihM1
              (by rwa [show k - 1 + 1 = k by omega0])
              (by rwa [show k - 1 - 1 = k - 2 by omega0]) hM
              (by rwa [show k - 1 + 1 = k by omega0])
            have hPsiEvenP := psi_even_eq_two_yk hTwo hy1 (by omega0 : 2 ≤ k) ihM1 ihK ihP1 hM hK hP
            have hAdd : Point.add (.affine xk yk hkOn) (.affine xm ym hmOn) = .affine xOdd yOdd hOddOn := by
              have hSp : 2 * k - 1 = k + (k - 1) := by omega0
              rw [hSp, Point.nsmul_add hTwo, hK, hM] at hOdd
              exact hOdd
            have hSub : Point.add (.affine xk yk hkOn) (Point.affine xm ym hmOn).neg = .affine x1 y1 h1 := by
              have hStep : Point.add (Point.nsmul 1 (.affine x1 y1 h1)) (Point.nsmul (k - 1) (.affine x1 y1 h1)) =
                  Point.nsmul k (.affine x1 y1 h1) := by
                rw [← Point.nsmul_add hTwo, show 1 + (k - 1) = k by omega0]
              have hC := congrArg (fun S => Point.add S (Point.nsmul (k - 1) (.affine x1 y1 h1)).neg) hStep
              rw [Point.add_neg_add_cancel hTwo, hK, hM] at hC
              exact hC.symm
            have hDiff := x_add_sub_diff hxNe hAdd hSub
            rw [hPsiOdd, hPsiEvenM, hPsiEvenP]
            calc (xOdd - x1) * (-((xk - xm) * divPoly E (.affine x1 y1 h1) (k - 1) ^ 2 *
                    divPoly E (.affine x1 y1 h1) k ^ 2)) ^ 2
                = ((xOdd - x1) * (xk - xm) ^ 2) *
                    (divPoly E (.affine x1 y1 h1) (k - 1) ^ 4 * divPoly E (.affine x1 y1 h1) k ^ 4) := by ring1
              _ = -(4 * yk * ym) *
                    (divPoly E (.affine x1 y1 h1) (k - 1) ^ 4 * divPoly E (.affine x1 y1 h1) k ^ 4) := by rw [hDiff]
              _ = -(2 * ym * divPoly E (.affine x1 y1 h1) (k - 1) ^ 4 *
                    (2 * yk * divPoly E (.affine x1 y1 h1) k ^ 4)) := by ring1

/-! ## Part 2: Exact symmetry and Ward periodicity when `P` has minimal order `d ≥ 3` -/

/-- Symmetry across `[0, d]` for a point of minimal order `d ≥ 3`:
`ψ_{d - r} * a^r = c * a * ψ_r` where `c = ψ_{d-1}` and `a = ψ_{d-1} * ψ_2 / ψ_{d-2}`. -/
private theorem divPoly_symmetry [DecidableEq K] (hTwo : (2 : K) ≠ 0) {E : WeierstrassCurve K}
    {x1 y1 : K} {h1 : y1 ^ 2 = E.evalCubic x1} {d : Nat} (hd : 3 ≤ d)
    (hZeroD : Point.nsmul d (.affine x1 y1 h1) = .zero)
    (hBZ : BeforeZero (.affine x1 y1 h1) (d - 1))
    (hInv : ∀ k, 1 ≤ k → k ≤ d - 1 → StepInv x1 y1 h1 k)
    (hPsiD : divPoly E (.affine x1 y1 h1) d = 0) :
    let c := divPoly E (.affine x1 y1 h1) (d - 1)
    let a := c * divPoly E (.affine x1 y1 h1) 2 / divPoly E (.affine x1 y1 h1) (d - 2)
    c ≠ 0 ∧ a ≠ 0 ∧
      (∀ r, r ≤ d → divPoly E (.affine x1 y1 h1) (d - r) * a ^ r =
        c * a * divPoly E (.affine x1 y1 h1) r) ∧
      a ^ (d - 2) = c ^ 2 := by
  set P := Point.affine x1 y1 h1
  set ψ := divPoly E P
  have hPsi0 : ψ 0 = 0 := divPoly_zero E P
  have hPsi1 : ψ 1 = 1 := divPoly_one E h1
  have hcNe : ψ (d - 1) ≠ 0 := (hInv (d - 1) (by omega0) (by omega0)).1
  have h2Ne : ψ 2 ≠ 0 := (hInv 2 (by omega0) (by omega0)).1
  have hDm2Ne : ψ (d - 2) ≠ 0 := (hInv (d - 2) (by omega0) (by omega0)).1
  set c := ψ (d - 1)
  set a := c * ψ 2 / ψ (d - 2)
  have haMul : a * ψ (d - 2) = c * ψ 2 := ExplicitField.div_mul_cancel _ hDm2Ne
  have haNe : a ≠ 0 := by
    intro ha0
    apply ExplicitField.mul_ne_zero hcNe h2Ne
    rw [← haMul, ha0]; ring1
  -- Prove ψ (d - r) * a ^ r = c * a * ψ r for all r ≤ d by structural induction on B!
  have hSymAux : ∀ B r, r ≤ B → r ≤ d → ψ (d - r) * a ^ r = c * a * ψ r := by
    intro B
    induction B with
    | zero =>
        intro r hr _
        have hr0 : r = 0 := by omega0
        subst hr0; rw [Nat.sub_zero, pow_zero, hPsiD, hPsi0]; ring1
    | succ B ih =>
        intro r hrB hrD
        match r with
        | 0 => rw [Nat.sub_zero, pow_zero, hPsiD, hPsi0]; ring1
        | 1 => rw [pow_one, hPsi1]; ring1
        | 2 =>
            calc ψ (d - 2) * a ^ 2 = (a * ψ (d - 2)) * a := by ring1
              _ = (c * ψ 2) * a := by rw [haMul]
              _ = c * a * ψ 2 := by ring1
        | k + 3 =>
            by_cases hEqD : k + 3 = d
            · rw [hEqD, Nat.sub_self, hPsiD, hPsi0]; ring1
            · -- Inductive step for m = k + 2 ∈ [2, d - 2]: use x_m = x_{d - m}!
              set m := k + 2
              have hm2 : 2 ≤ m := by omega0
              have hmLe : m ≤ d - 2 := by omega0
              have ihM := ih m (by omega0) (by omega0)
              have ihM1 := ih (m - 1) (by omega0) (by omega0)
              -- Extract x_m = x_{d - m} from m • P = -((d - m) • P)!
              rcases nsmul_affine_of_ne_zero (hBZ m (by omega0) (by omega0)) with ⟨xm, ym, hmOn, hM⟩
              rcases nsmul_affine_of_ne_zero (hBZ (d - m) (by omega0) (by omega0)) with ⟨xdm, ydm, hdmOn, hDM⟩
              have hSumZero : Point.add (Point.nsmul m P) (Point.nsmul (d - m) P) = .zero := by
                rw [← Point.nsmul_add hTwo, show m + (d - m) = d by omega0]; exact hZeroD
              have hNegEq : Point.nsmul m P = (Point.nsmul (d - m) P).neg :=
                Point.eq_neg_of_add_eq_zero hTwo hSumZero
              rw [hM, hDM] at hNegEq
              have hxEq : xm = xdm := (Point.affine.inj hNegEq).1
              have hXm := (hInv m (by omega0) (by omega0)).2 xm ym hmOn hM
              have hXdm := (hInv (d - m) (by omega0) (by omega0)).2 xdm ydm hdmOn hDM
              have hSub1 : d - m - 1 = d - (m + 1) := by omega0
              have hAdd1 : d - m + 1 = d - (m - 1) := by omega0
              rw [hSub1, hAdd1] at hXdm
              -- Cross-multiply: (ψ(d - m - 1) ψ(d - m + 1)) * ψ(m)^2 = (ψ(m - 1) ψ(m + 1)) * ψ(d - m)^2
              have hCross : ψ (d - (m + 1)) * ψ (d - (m - 1)) * ψ m ^ 2 =
                  ψ (m - 1) * ψ (m + 1) * ψ (d - m) ^ 2 := by
                calc ψ (d - (m + 1)) * ψ (d - (m - 1)) * ψ m ^ 2
                    = -( -(ψ (d - (m + 1)) * ψ (d - (m - 1))) ) * ψ m ^ 2 := by ring1
                  _ = -((xdm - x1) * ψ (d - m) ^ 2) * ψ m ^ 2 := by rw [← hXdm]
                  _ = -((xm - x1) * ψ m ^ 2) * ψ (d - m) ^ 2 := by rw [hxEq]; ring1
                  _ = -(-(ψ (m - 1) * ψ (m + 1))) * ψ (d - m) ^ 2 := by rw [← hXm]
                  _ = ψ (m - 1) * ψ (m + 1) * ψ (d - m) ^ 2 := by ring1
              have hDen : c * a * ψ (m - 1) * ψ m ^ 2 * a ^ (m - 1) ≠ 0 :=
                ExplicitField.mul_ne_zero
                  (ExplicitField.mul_ne_zero
                    (ExplicitField.mul_ne_zero (ExplicitField.mul_ne_zero hcNe haNe)
                      (hInv (m - 1) (by omega0) (by omega0)).1)
                    (ExplicitField.square_nonzero_of_nonzero (hInv m (by omega0) (by omega0)).1))
                  (ExplicitField.pow_ne_zero_of_ne_zero haNe (m - 1))
              apply ExplicitField.eq_of_mul_eq_mul_left hDen
              have hExp1 : a ^ (m + 1) * a ^ (m - 1) = (a ^ m) ^ 2 := by
                rw [← pow_add, show m + 1 + (m - 1) = m + m by omega0, pow_add]; ring1
              calc c * a * ψ (m - 1) * ψ m ^ 2 * a ^ (m - 1) * (ψ (d - (m + 1)) * a ^ (m + 1))
                  = (c * a * ψ (m - 1)) * (ψ (d - (m + 1)) * ψ m ^ 2) * (a ^ (m + 1) * a ^ (m - 1)) := by ring1
                _ = (ψ (d - (m - 1)) * a ^ (m - 1)) * (ψ (d - (m + 1)) * ψ m ^ 2) * (a ^ m) ^ 2 := by
                    rw [← ihM1, hExp1]
                _ = (ψ (d - (m + 1)) * ψ (d - (m - 1)) * ψ m ^ 2) * (a ^ m) ^ 2 * a ^ (m - 1) := by ring1
                _ = (ψ (m - 1) * ψ (m + 1) * ψ (d - m) ^ 2) * (a ^ m) ^ 2 * a ^ (m - 1) := by rw [hCross]
                _ = ψ (m - 1) * ψ (m + 1) * (ψ (d - m) * a ^ m) ^ 2 * a ^ (m - 1) := by ring1
                _ = ψ (m - 1) * ψ (m + 1) * (c * a * ψ m) ^ 2 * a ^ (m - 1) := by rw [ihM]
                _ = c * a * ψ (m - 1) * ψ m ^ 2 * a ^ (m - 1) * (c * a * ψ (m + 1)) := by ring1
  have hSym : ∀ r, r ≤ d → ψ (d - r) * a ^ r = c * a * ψ r := fun r hr => hSymAux r r (Nat.le_refl r) hr
  have hPowEq : a ^ (d - 2) = c ^ 2 := by
    have hAt := hSym (d - 1) (by omega0)
    rw [show d - (d - 1) = 1 by omega0, hPsi1] at hAt
    apply ExplicitField.eq_of_mul_eq_mul_right haNe
    have hExp : a ^ (d - 2) * a = a ^ (d - 1) := by
      rw [← pow_succ, show d - 2 + 1 = d - 1 by omega0]
    rw [hExp]
    calc a ^ (d - 1) = 1 * a ^ (d - 1) := by ring1
      _ = c * a * c := hAt
      _ = c ^ 2 * a := by ring1
  exact ⟨hcNe, haNe, hSym, hPowEq⟩

/-- Ward periodicity shift law for a point of minimal order `d ≥ 3`:
`ψ (m + d) = -c * a^(m + 1) * ψ m` for every `m : Nat`. -/
private theorem divPoly_shift {E : WeierstrassCurve K}
    {x1 y1 : K} {h1 : y1 ^ 2 = E.evalCubic x1} (hTwo : (2 : K) ≠ 0) (hy1 : y1 ≠ 0)
    {d : Nat} (hd : 3 ≤ d)
    (hPsiD : divPoly E (.affine x1 y1 h1) d = 0)
    {c a : K} (hcEq : c = divPoly E (.affine x1 y1 h1) (d - 1))
    (haNe : a ≠ 0)
    (hSym : ∀ r, r ≤ d → divPoly E (.affine x1 y1 h1) (d - r) * a ^ r =
      c * a * divPoly E (.affine x1 y1 h1) r)
    (hPowEq : a ^ (d - 2) = c ^ 2) :
    ∀ B m, m ≤ B →
      divPoly E (.affine x1 y1 h1) (m + d) =
        -(c * a ^ (m + 1) * divPoly E (.affine x1 y1 h1) m) := by
  set P := Point.affine x1 y1 h1
  set ψ := divPoly E P
  have hPsi0 : ψ 0 = 0 := divPoly_zero E P
  have hPsi1 : ψ 1 = 1 := divPoly_one E h1
  have hPsi2 : ψ 2 = 2 * y1 := divPoly_two E h1
  have hPsiOdd : ∀ m, 1 ≤ m → ψ (2 * m + 1) = ψ (m + 2) * ψ m ^ 3 - ψ (m - 1) * ψ (m + 1) ^ 3 :=
    fun m hm => divPoly_odd E h1 hm
  have hPsiEven : ∀ m, 2 ≤ m →
      2 * y1 * ψ (2 * m) = ψ m * (ψ (m + 2) * ψ (m - 1) ^ 2 - ψ (m - 2) * ψ (m + 1) ^ 2) :=
    fun m hm => divPoly_even E h1 hm
  have h2y1 : 2 * y1 ≠ 0 := ExplicitField.mul_ne_zero hTwo hy1
  have hAux : ∀ B m, m ≤ B → ψ (m + d) = -(c * a ^ (m + 1) * ψ m) := by
    intro B
    induction B with
    | zero =>
        intro m hm
        have hm0 : m = 0 := by omega0
        subst hm0; rw [Nat.zero_add, hPsiD, hPsi0]; ring1
    | succ B ih =>
        intro m hmB
        by_cases hm0 : m = 0
        · subst hm0; rw [Nat.zero_add, hPsiD, hPsi0]; ring1
        · by_cases hGe5 : 5 ≤ m + d
          swap
          · have hd3 : d = 3 := by omega0
            have hm1 : m = 1 := by omega0
            subst hd3; subst hm1
            -- ψ 4 = -c * a^2 * ψ 1 when d = 3 and ψ 3 = 0!
            have hc2 : c = 2 * y1 := by rw [hcEq, show 3 - 1 = 2 by omega0, hPsi2]
            have haEq : a = (2 * y1) ^ 2 := by
              have hP := hPowEq
              rw [show 3 - 2 = 1 by omega0, pow_one, hc2] at hP
              exact hP
            rw [show 1 + 3 = 4 by omega0, hPsi1, hc2, haEq]
            dsimp only [ψ, P, divPoly]
            rw [ite_eq_left rfl, divPolyReduced_four]
            have hR3 : divPolyReduced E x1 3 = 0 := hPsiD
            rw [hR3, ← h1]
            ring1
          · -- Now N = m + d ≥ 5!
            by_cases hOdd : (m + d) % 2 = 1
            · set k := (m + d) / 2
              have hk2 : 2 ≤ k := by omega0
              have hk1 : 1 ≤ k := by omega0
              have hEq : m + d = 2 * k + 1 := by omega0
              rw [hEq, hPsiOdd k hk1]
              by_cases hGe : d + 1 ≤ k
              · -- Case k ≥ d + 1: write k = k' + d (k' ≥ 1)
                set k' := k - d
                have hk'1 : 1 ≤ k' := by omega0
                have hP2 : k + 2 = (k' + 2) + d := by omega0
                have hK : k = k' + d := by omega0
                have hM1 : k - 1 = (k' - 1) + d := by omega0
                have hP1 : k + 1 = (k' + 1) + d := by omega0
                have hM : m = (2 * k' + 1) + d := by omega0
                have ihP2 := ih (k' + 2) (by omega0)
                have ihK := ih k' (by omega0)
                have ihM1 := ih (k' - 1) (by omega0)
                have ihP1 := ih (k' + 1) (by omega0)
                have ihM := ih (2 * k' + 1) (by omega0)
                rw [hP2, hM1, hP1, hK, ihP2, ihK, ihM1, ihP1, hM, ihM]
                rw [hPsiOdd k' hk'1]
                have hA1 : a ^ (k' + 2 + 1) * (a ^ (k' + 1)) ^ 3 = a ^ (4 * k' + 6) := by
                  rw [← pow_mul, ← pow_add, show k' + 2 + 1 + (k' + 1) * 3 = 4 * k' + 6 by omega0]
                have hA2 : a ^ (k' - 1 + 1) * (a ^ (k' + 1 + 1)) ^ 3 = a ^ (4 * k' + 6) := by
                  rw [← pow_mul, ← pow_add, show k' - 1 + 1 + (k' + 1 + 1) * 3 = 4 * k' + 6 by omega0]
                have hA3 : a ^ (2 * k' + 1 + d + 1) * a ^ (2 * k' + 1 + 1) =
                    a ^ (d - 2) * a ^ (4 * k' + 6) := by
                  rw [← pow_add, ← pow_add,
                    show 2 * k' + 1 + d + 1 + (2 * k' + 1 + 1) = (d - 2) + (4 * k' + 6) by omega0]
                calc -(c * a ^ (k' + 2 + 1) * ψ (k' + 2)) * (-(c * a ^ (k' + 1) * ψ k')) ^ 3 -
                      -(c * a ^ (k' - 1 + 1) * ψ (k' - 1)) * (-(c * a ^ (k' + 1 + 1) * ψ (k' + 1))) ^ 3
                    = c ^ 4 * (a ^ (k' + 2 + 1) * (a ^ (k' + 1)) ^ 3) * (ψ (k' + 2) * ψ k' ^ 3) -
                      c ^ 4 * (a ^ (k' - 1 + 1) * (a ^ (k' + 1 + 1)) ^ 3) * (ψ (k' - 1) * ψ (k' + 1) ^ 3) := by ring1
                  _ = c ^ 4 * a ^ (4 * k' + 6) * (ψ (k' + 2) * ψ k' ^ 3 - ψ (k' - 1) * ψ (k' + 1) ^ 3) := by
                      rw [hA1, hA2]; ring1
                  _ = c ^ 2 * a ^ (d - 2) * a ^ (4 * k' + 6) *
                        (ψ (k' + 2) * ψ k' ^ 3 - ψ (k' - 1) * ψ (k' + 1) ^ 3) := by rw [hPowEq]; ring1
                  _ = c ^ 2 * (a ^ (2 * k' + 1 + d + 1) * a ^ (2 * k' + 1 + 1)) *
                        (ψ (k' + 2) * ψ k' ^ 3 - ψ (k' - 1) * ψ (k' + 1) ^ 3) := by rw [hA3]; ring1
                  _ = -(c * a ^ (2 * k' + 1 + d + 1) *
                        -(c * a ^ (2 * k' + 1 + 1) *
                          (ψ (k' + 2) * ψ k' ^ 3 - ψ (k' - 1) * ψ (k' + 1) ^ 3))) := by ring1
              · by_cases hEqD : k = d
                · -- Case k = d, m = d + 1
                  have hmEq : m = d + 1 := by omega0
                  have ih1 := ih 1 (by omega0)
                  rw [hEqD, hPsiD, show d + 1 = 1 + d by omega0, ih1, hPsi1, ← hcEq, hmEq,
                    show d + 1 = 1 + d by omega0, ih1, hPsi1]
                  have hExp : a ^ (1 + d + 1) * a ^ (1 + 1) = a ^ (d - 2) * a ^ 6 := by
                    rw [← pow_add, ← pow_add, show 1 + d + 1 + (1 + 1) = (d - 2) + 6 by omega0]
                  calc ψ (d + 2) * 0 ^ 3 - c * (-(c * a ^ (1 + 1) * 1)) ^ 3
                      = c ^ 4 * a ^ 6 := by ring1
                    _ = c ^ 2 * a ^ (d - 2) * a ^ 6 := by rw [hPowEq]; ring1
                    _ = c ^ 2 * (a ^ (1 + d + 1) * a ^ (1 + 1)) := by rw [hExp]; ring1
                    _ = -(c * a ^ (1 + d + 1) * -(c * a ^ (1 + 1) * 1)) := by ring1
                · by_cases hEqDm1 : k = d - 1
                  · -- Case k = d - 1, m = d - 1
                    have hmEq : m = d - 1 := by omega0
                    have ih1 := ih 1 (by omega0)
                    rw [hEqDm1, show d - 1 + 2 = 1 + d by omega0, show d - 1 + 1 = d by omega0,
                      ih1, hPsi1, hPsiD, hmEq, ← hcEq]
                    have hExp : a ^ (d - 1 + 1) = a ^ (d - 2) * a ^ 2 := by
                      rw [← pow_add, show d - 1 + 1 = (d - 2) + 2 by omega0]
                    calc -(c * a ^ (1 + 1) * 1) * c ^ 3 - ψ (d - 1 - 1) * 0 ^ 3
                        = -(c * (c ^ 2 * a ^ 2) * c) := by ring1
                      _ = -(c * (a ^ (d - 2) * a ^ 2) * c) := by rw [← hPowEq]
                      _ = -(c * a ^ (d - 1 + 1) * c) := by rw [← hExp]
                  · -- Case k ≤ d - 2: reflect across d via j = d - k - 1!
                    set j := d - k - 1
                    have hj1 : 1 ≤ j := by omega0
                    have h2j1 : 2 * j + 1 = d - m := by omega0
                    have hS1 := hSym (j - 1) (by omega0)
                    have hS2 := hSym (j + 1) (by omega0)
                    have hS3 := hSym (j + 2) (by omega0)
                    have hS4 := hSym j (by omega0)
                    have hSm := hSym m (by omega0)
                    rw [show d - (j - 1) = k + 2 by omega0] at hS1
                    rw [show d - (j + 1) = k by omega0] at hS2
                    rw [show d - (j + 2) = k - 1 by omega0] at hS3
                    rw [show d - j = k + 1 by omega0] at hS4
                    -- Multiply by a^(4*j + 2 + m) ≠ 0!
                    apply ExplicitField.eq_of_mul_eq_mul_right
                      (ExplicitField.pow_ne_zero_of_ne_zero haNe (4 * j + 2 + m))
                    have hE1 : a ^ (4 * j + 2 + m) = a ^ (j - 1) * (a ^ (j + 1)) ^ 3 * a ^ m := by
                      rw [← pow_mul, ← pow_add, ← pow_add,
                        show 4 * j + 2 + m = j - 1 + (j + 1) * 3 + m by omega0]
                    have hE2 : a ^ (4 * j + 2 + m) = a ^ (j + 2) * (a ^ j) ^ 3 * a ^ m := by
                      rw [← pow_mul, ← pow_add, ← pow_add,
                        show 4 * j + 2 + m = j + 2 + j * 3 + m by omega0]
                    have hE3 : a ^ (m + 1) * a ^ (4 * j + 2 + m) = (a ^ (d - 2)) ^ 2 * a ^ 5 := by
                      rw [← pow_mul, ← pow_add, ← pow_add,
                        show m + 1 + (4 * j + 2 + m) = (d - 2) * 2 + 5 by omega0]
                    have hSplit :
                        (ψ (k + 2) * ψ k ^ 3 - ψ (k - 1) * ψ (k + 1) ^ 3) * a ^ (4 * j + 2 + m) =
                        (ψ (k + 2) * a ^ (j - 1)) * (ψ k * a ^ (j + 1)) ^ 3 * a ^ m -
                        (ψ (k - 1) * a ^ (j + 2)) * (ψ (k + 1) * a ^ j) ^ 3 * a ^ m := by
                      have hT1 : ψ (k + 2) * ψ k ^ 3 * a ^ (4 * j + 2 + m) =
                          (ψ (k + 2) * a ^ (j - 1)) * (ψ k * a ^ (j + 1)) ^ 3 * a ^ m := by
                        rw [hE1]; ring1
                      have hT2 : ψ (k - 1) * ψ (k + 1) ^ 3 * a ^ (4 * j + 2 + m) =
                          (ψ (k - 1) * a ^ (j + 2)) * (ψ (k + 1) * a ^ j) ^ 3 * a ^ m := by
                        rw [hE2]; ring1
                      calc _ = ψ (k + 2) * ψ k ^ 3 * a ^ (4 * j + 2 + m) -
                              ψ (k - 1) * ψ (k + 1) ^ 3 * a ^ (4 * j + 2 + m) := by ring1
                        _ = _ := by rw [hT1, hT2]
                    calc (ψ (k + 2) * ψ k ^ 3 - ψ (k - 1) * ψ (k + 1) ^ 3) * a ^ (4 * j + 2 + m)
                        = (ψ (k + 2) * a ^ (j - 1)) * (ψ k * a ^ (j + 1)) ^ 3 * a ^ m -
                          (ψ (k - 1) * a ^ (j + 2)) * (ψ (k + 1) * a ^ j) ^ 3 * a ^ m := hSplit
                      _ = (c * a * ψ (j - 1)) * (c * a * ψ (j + 1)) ^ 3 * a ^ m -
                          (c * a * ψ (j + 2)) * (c * a * ψ j) ^ 3 * a ^ m := by
                            rw [hS1, hS2, hS3, hS4]
                      _ = -(c ^ 4 * a ^ 4 * (ψ (j + 2) * ψ j ^ 3 - ψ (j - 1) * ψ (j + 1) ^ 3) * a ^ m) := by ring1
                      _ = -(c ^ 4 * a ^ 4 * (ψ (2 * j + 1) * a ^ m)) := by
                            rw [← hPsiOdd j hj1]; ring1
                      _ = -(c ^ 4 * a ^ 4 * (ψ (d - m) * a ^ m)) := by rw [h2j1]
                      _ = -(c ^ 4 * a ^ 4 * (c * a * ψ m)) := by rw [hSm]
                      _ = -(c * (c ^ 2) ^ 2 * a ^ 5 * ψ m) := by ring1
                      _ = -(c * ((a ^ (d - 2)) ^ 2 * a ^ 5) * ψ m) := by rw [← hPowEq]; ring1
                      _ = -(c * (a ^ (m + 1) * a ^ (4 * j + 2 + m)) * ψ m) := by rw [← hE3]
                      _ = -(c * a ^ (m + 1) * ψ m) * a ^ (4 * j + 2 + m) := by ring1
            · -- Even case m + d = 2 * k (k ≥ 3)
              set k := (m + d) / 2
              have hk3 : 3 ≤ k := by omega0
              have hk2 : 2 ≤ k := by omega0
              have hEq : m + d = 2 * k := by omega0
              rw [hEq]
              apply ExplicitField.eq_of_mul_eq_mul_left h2y1
              rw [hPsiEven k hk2]
              by_cases hGe : d + 2 ≤ k
              · -- Case k ≥ d + 2: write k = k' + d (k' ≥ 2)
                set k' := k - d
                have hk'2 : 2 ≤ k' := by omega0
                have hP2 : k + 2 = (k' + 2) + d := by omega0
                have hM1 : k - 1 = (k' - 1) + d := by omega0
                have hM2 : k - 2 = (k' - 2) + d := by omega0
                have hP1 : k + 1 = (k' + 1) + d := by omega0
                have hK : k = k' + d := by omega0
                have hM : m = 2 * k' + d := by omega0
                have ihK := ih k' (by omega0)
                have ihP2 := ih (k' + 2) (by omega0)
                have ihM1 := ih (k' - 1) (by omega0)
                have ihM2 := ih (k' - 2) (by omega0)
                have ihP1 := ih (k' + 1) (by omega0)
                have ihM := ih (2 * k') (by omega0)
                rw [hP2, hM1, hM2, hP1, hK, ihK, ihP2, ihM1, ihM2, ihP1, hM, ihM]
                have hRec := hPsiEven k' hk'2
                have hA1 : a ^ (k' + 1) * a ^ (k' + 2 + 1) * (a ^ (k' - 1 + 1)) ^ 2 = a ^ (4 * k' + 4) := by
                  rw [← pow_mul, ← pow_add, ← pow_add,
                    show k' + 1 + (k' + 2 + 1) + (k' - 1 + 1) * 2 = 4 * k' + 4 by omega0]
                have hA2 : a ^ (k' + 1) * a ^ (k' - 2 + 1) * (a ^ (k' + 1 + 1)) ^ 2 = a ^ (4 * k' + 4) := by
                  rw [← pow_mul, ← pow_add, ← pow_add,
                    show k' + 1 + (k' - 2 + 1) + (k' + 1 + 1) * 2 = 4 * k' + 4 by omega0]
                have hA3 : a ^ (2 * k' + d + 1) * a ^ (2 * k' + 1) = a ^ (d - 2) * a ^ (4 * k' + 4) := by
                  rw [← pow_add, ← pow_add,
                    show 2 * k' + d + 1 + (2 * k' + 1) = (d - 2) + (4 * k' + 4) by omega0]
                calc -(c * a ^ (k' + 1) * ψ k') *
                      (-(c * a ^ (k' + 2 + 1) * ψ (k' + 2)) * (-(c * a ^ (k' - 1 + 1) * ψ (k' - 1))) ^ 2 -
                        -(c * a ^ (k' - 2 + 1) * ψ (k' - 2)) * (-(c * a ^ (k' + 1 + 1) * ψ (k' + 1))) ^ 2)
                    = c ^ 4 * (a ^ (k' + 1) * a ^ (k' + 2 + 1) * (a ^ (k' - 1 + 1)) ^ 2) *
                        (ψ k' * (ψ (k' + 2) * ψ (k' - 1) ^ 2)) -
                      c ^ 4 * (a ^ (k' + 1) * a ^ (k' - 2 + 1) * (a ^ (k' + 1 + 1)) ^ 2) *
                        (ψ k' * (ψ (k' - 2) * ψ (k' + 1) ^ 2)) := by ring1
                  _ = c ^ 4 * a ^ (4 * k' + 4) *
                        (ψ k' * (ψ (k' + 2) * ψ (k' - 1) ^ 2 - ψ (k' - 2) * ψ (k' + 1) ^ 2)) := by
                          rw [hA1, hA2]; ring1
                  _ = c ^ 4 * a ^ (4 * k' + 4) * (2 * y1 * ψ (2 * k')) := by rw [← hRec]
                  _ = 2 * y1 * (c ^ 2 * a ^ (d - 2) * a ^ (4 * k' + 4) * ψ (2 * k')) := by rw [hPowEq]; ring1
                  _ = 2 * y1 * (c ^ 2 * (a ^ (2 * k' + d + 1) * a ^ (2 * k' + 1)) * ψ (2 * k')) := by
                        rw [hA3]; ring1
                  _ = 2 * y1 * -(c * a ^ (2 * k' + d + 1) * -(c * a ^ (2 * k' + 1) * ψ (2 * k'))) := by ring1
              · by_cases hEqP1 : k = d + 1
                · -- Case k = d + 1, m = d + 2
                  have hmEq : m = d + 2 := by omega0
                  have ih1 := ih 1 (by omega0)
                  have ih2 := ih 2 (by omega0)
                  rw [hEqP1, show d + 1 = 1 + d by omega0, show 1 + d - 1 = d by omega0,
                    show 1 + d - 2 = d - 1 by omega0, show 1 + d + 1 = 2 + d by omega0,
                    ih1, hPsi1, hPsiD, ← hcEq, ih2, hPsi2, hmEq,
                    show d + 2 = 2 + d by omega0, ih2, hPsi2]
                  have hExp : a ^ (2 + d + 1) * a ^ (2 + 1) = a ^ (d - 2) * a ^ 8 := by
                    rw [← pow_add, ← pow_add, show 2 + d + 1 + (2 + 1) = (d - 2) + 8 by omega0]
                  calc -(c * a ^ (1 + 1) * 1) *
                        (ψ (1 + d + 2) * 0 ^ 2 - c * (-(c * a ^ (2 + 1) * (2 * y1))) ^ 2)
                      = 2 * y1 * (c ^ 4 * a ^ 8 * (2 * y1)) := by ring1
                    _ = 2 * y1 * (c ^ 2 * a ^ (d - 2) * a ^ 8 * (2 * y1)) := by rw [hPowEq]; ring1
                    _ = 2 * y1 * (c ^ 2 * (a ^ (2 + d + 1) * a ^ (2 + 1)) * (2 * y1)) := by rw [hExp]; ring1
                    _ = 2 * y1 * -(c * a ^ (2 + d + 1) * -(c * a ^ (2 + 1) * (2 * y1))) := by ring1
                · by_cases hEqD : k = d
                  · -- Case k = d, m = d
                    have hmEq : m = d := by omega0
                    rw [hEqD, hPsiD, hmEq, hPsiD]; ring1
                  · by_cases hEqDm1 : k = d - 1
                    · -- Case k = d - 1, m = d - 2
                      have hmEq : m = d - 2 := by omega0
                      have ih1 := ih 1 (by omega0)
                      have hS2 := hSym 2 (by omega0)
                      rw [hPsi2] at hS2
                      rw [hEqDm1, show d - 1 + 2 = 1 + d by omega0, show d - 1 - 1 = d - 2 by omega0,
                        show d - 1 + 1 = d by omega0, ih1, hPsi1, hPsiD, ← hcEq, hmEq]
                      -- Multiply by a^2 ≠ 0 to use hS2 : ψ(d - 2) * a^2 = c * a * (2 * y1)!
                      apply ExplicitField.eq_of_mul_eq_mul_right (ExplicitField.square_nonzero_of_nonzero haNe)
                      have hExp : a ^ (d - 2 + 1) * a ^ 2 = a ^ (d - 2) * a ^ 3 := by
                        rw [← pow_add, ← pow_add, show d - 2 + 1 + 2 = (d - 2) + 3 by omega0]
                      calc c * (-(c * a ^ (1 + 1) * 1) * ψ (d - 2) ^ 2 - ψ (d - 1 - 2) * 0 ^ 2) * a ^ 2
                          = -(c ^ 2 * a ^ 2 * (ψ (d - 2) * a ^ 2) * ψ (d - 2)) := by ring1
                        _ = -(c ^ 2 * a ^ 2 * (c * a * (2 * y1)) * ψ (d - 2)) := by rw [hS2]
                        _ = 2 * y1 * -(c * (c ^ 2 * a ^ 3) * ψ (d - 2)) := by ring1
                        _ = 2 * y1 * -(c * (a ^ (d - 2) * a ^ 3) * ψ (d - 2)) := by rw [← hPowEq]
                        _ = 2 * y1 * -(c * (a ^ (d - 2 + 1) * a ^ 2) * ψ (d - 2)) := by rw [← hExp]
                        _ = 2 * y1 * -(c * a ^ (d - 2 + 1) * ψ (d - 2)) * a ^ 2 := by ring1
                    · -- Case k ≤ d - 2: reflect via j = d - k (2 ≤ j, 2 * j = d - m)!
                      set j := d - k
                      have hj2 : 2 ≤ j := by omega0
                      have h2j : 2 * j = d - m := by omega0
                      have hSk := hSym j (by omega0)
                      have hS1 := hSym (j - 2) (by omega0)
                      have hS2 := hSym (j + 1) (by omega0)
                      have hS3 := hSym (j + 2) (by omega0)
                      have hS4 := hSym (j - 1) (by omega0)
                      have hSm := hSym m (by omega0)
                      rw [show d - j = k by omega0] at hSk
                      rw [show d - (j - 2) = k + 2 by omega0] at hS1
                      rw [show d - (j + 1) = k - 1 by omega0] at hS2
                      rw [show d - (j + 2) = k - 2 by omega0] at hS3
                      rw [show d - (j - 1) = k + 1 by omega0] at hS4
                      apply ExplicitField.eq_of_mul_eq_mul_right
                        (ExplicitField.pow_ne_zero_of_ne_zero haNe (4 * j + m))
                      have hE1 : a ^ (4 * j + m) = a ^ j * a ^ (j - 2) * (a ^ (j + 1)) ^ 2 * a ^ m := by
                        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add,
                          show 4 * j + m = j + (j - 2) + (j + 1) * 2 + m by omega0]
                      have hE2 : a ^ (4 * j + m) = a ^ j * a ^ (j + 2) * (a ^ (j - 1)) ^ 2 * a ^ m := by
                        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add,
                          show 4 * j + m = j + (j + 2) + (j - 1) * 2 + m by omega0]
                      have hE3 : a ^ (m + 1) * a ^ (4 * j + m) = (a ^ (d - 2)) ^ 2 * a ^ 5 := by
                        rw [← pow_mul, ← pow_add, ← pow_add,
                          show m + 1 + (4 * j + m) = (d - 2) * 2 + 5 by omega0]
                      have hSplit :
                          ψ k * (ψ (k + 2) * ψ (k - 1) ^ 2 - ψ (k - 2) * ψ (k + 1) ^ 2) * a ^ (4 * j + m) =
                          (ψ k * a ^ j) * ((ψ (k + 2) * a ^ (j - 2)) * (ψ (k - 1) * a ^ (j + 1)) ^ 2) * a ^ m -
                          (ψ k * a ^ j) * ((ψ (k - 2) * a ^ (j + 2)) * (ψ (k + 1) * a ^ (j - 1)) ^ 2) * a ^ m := by
                        have hT1 : ψ k * (ψ (k + 2) * ψ (k - 1) ^ 2) * a ^ (4 * j + m) =
                            (ψ k * a ^ j) * ((ψ (k + 2) * a ^ (j - 2)) * (ψ (k - 1) * a ^ (j + 1)) ^ 2) * a ^ m := by
                          rw [hE1]; ring1
                        have hT2 : ψ k * (ψ (k - 2) * ψ (k + 1) ^ 2) * a ^ (4 * j + m) =
                            (ψ k * a ^ j) * ((ψ (k - 2) * a ^ (j + 2)) * (ψ (k + 1) * a ^ (j - 1)) ^ 2) * a ^ m := by
                          rw [hE2]; ring1
                        calc _ = ψ k * (ψ (k + 2) * ψ (k - 1) ^ 2) * a ^ (4 * j + m) -
                                ψ k * (ψ (k - 2) * ψ (k + 1) ^ 2) * a ^ (4 * j + m) := by ring1
                          _ = _ := by rw [hT1, hT2]
                      calc ψ k * (ψ (k + 2) * ψ (k - 1) ^ 2 - ψ (k - 2) * ψ (k + 1) ^ 2) * a ^ (4 * j + m)
                          = (ψ k * a ^ j) * ((ψ (k + 2) * a ^ (j - 2)) * (ψ (k - 1) * a ^ (j + 1)) ^ 2) * a ^ m -
                            (ψ k * a ^ j) * ((ψ (k - 2) * a ^ (j + 2)) * (ψ (k + 1) * a ^ (j - 1)) ^ 2) *
                              a ^ m := hSplit
                        _ = (c * a * ψ j) * ((c * a * ψ (j - 2)) * (c * a * ψ (j + 1)) ^ 2) * a ^ m -
                            (c * a * ψ j) * ((c * a * ψ (j + 2)) * (c * a * ψ (j - 1)) ^ 2) * a ^ m := by
                              rw [hSk, hS1, hS2, hS3, hS4]
                        _ = -(c ^ 4 * a ^ 4 *
                              (ψ j * (ψ (j + 2) * ψ (j - 1) ^ 2 - ψ (j - 2) * ψ (j + 1) ^ 2)) * a ^ m) := by ring1
                        _ = -(c ^ 4 * a ^ 4 * (2 * y1 * ψ (2 * j)) * a ^ m) := by
                              rw [← hPsiEven j hj2]
                        _ = 2 * y1 * -(c ^ 4 * a ^ 4 * (ψ (d - m) * a ^ m)) := by rw [h2j]; ring1
                        _ = 2 * y1 * -(c ^ 4 * a ^ 4 * (c * a * ψ m)) := by rw [hSm]
                        _ = 2 * y1 * -(c * (c ^ 2) ^ 2 * a ^ 5 * ψ m) := by ring1
                        _ = 2 * y1 * -(c * ((a ^ (d - 2)) ^ 2 * a ^ 5) * ψ m) := by rw [← hPowEq]; ring1
                        _ = 2 * y1 * -(c * (a ^ (m + 1) * a ^ (4 * j + m)) * ψ m) := by rw [← hE3]
                        _ = 2 * y1 * -(c * a ^ (m + 1) * ψ m) * a ^ (4 * j + m) := by ring1
  exact hAux

/-- Find constructively either that `BeforeZero P N` holds, or the minimal `d ∈ [1, N]` with
`d • P = 𝒪` and `BeforeZero P (d - 1)`. -/
private theorem findMinimalZero [DecidableEq K] {E : WeierstrassCurve K} (P : Point E) :
    ∀ N : Nat, BeforeZero P N ∨
      ∃ d, 1 ≤ d ∧ d ≤ N ∧ Point.nsmul d P = .zero ∧ BeforeZero P (d - 1)
  | 0 => Or.inl (fun k hk1 hk0 => False.elim (by omega0))
  | N + 1 =>
      match findMinimalZero P N with
      | Or.inr ⟨d, hd1, hdN, hZero, hBZ⟩ => Or.inr ⟨d, hd1, by omega0, hZero, hBZ⟩
      | Or.inl hBZN =>
          if hEq : Point.nsmul (N + 1) P = .zero then
            Or.inr ⟨N + 1, by omega0, Nat.le_refl _, hEq, hBZN⟩
          else
            Or.inl (fun k hk1 hkLe => by
              by_cases hTop : k = N + 1
              · subst hTop; exact hEq
              · exact hBZN k hk1 (by omega0))

/-- Periodic zero characterization for multiples of a point with minimal order `d`. -/
private theorem nsmul_mod_eq_zero_iff [DecidableEq K] (hTwo : (2 : K) ≠ 0) {E : WeierstrassCurve K}
    {P : Point E} {d : Nat}
    (hZeroD : Point.nsmul d P = .zero) (hBZ : BeforeZero P (d - 1))
    {q r : Nat} (hr : r < d) :
    Point.nsmul (q * d + r) P = .zero ↔ r = 0 := by
  have hStep : Point.nsmul (q * d + r) P = Point.nsmul r P := by
    rw [Point.nsmul_add hTwo, Point.nsmul_mul hTwo, hZeroD, Point.nsmul_zero, Point.zero_add]
  rw [hStep]
  constructor
  · intro h0
    by_cases hR : r = 0
    · exact hR
    · exact False.elim (hBZ r (by omega0) (by omega0) h0)
  · intro hR
    rw [hR]; rfl

/-! ## Unconditional Torsion Theorem -/

/-- **Unconditional Elliptic Division-Polynomial Torsion Theorem**:
for any smooth 3-parameter Weierstrass curve `E` over an explicit field `K` with `(2 : K) ≠ 0`,
any point `P : Point E`, and any `n : Nat`,
`Point.nsmul n P = .zero ↔ divPoly E P n = 0`. -/
theorem nsmul_eq_zero_iff_divPoly_eq_zero [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {E : WeierstrassCurve K} (P : Point E) (n : Nat) :
    Point.nsmul n P = .zero ↔ divPoly E P n = 0 := by
  cases n with
  | zero => exact ⟨fun _ => divPoly_zero E P, fun _ => rfl⟩
  | succ m =>
    have hn : 1 ≤ m + 1 := by omega0
    set n := m + 1
    cases P with
  | zero =>
      exact ⟨fun _ => rfl, fun _ => Point.nsmul_zero n⟩
  | affine x y hOn =>
      by_cases hy0 : y = 0
      · -- Case 1: 2-torsion (y = 0)
        subst hy0
        have hf0 : E.evalCubic x = 0 := by
          calc E.evalCubic x = (0 : K) ^ 2 := hOn.symm
            _ = 0 := by ring1
        rw [nsmul_two_torsion hOn n]
        dsimp only [divPoly]
        by_cases hEv : n % 2 = 0
        · rw [ite_eq_left hEv, ite_eq_left hEv]
          exact ⟨fun _ => by ring1, fun _ => rfl⟩
        · rw [ite_eq_right hEv, ite_eq_right hEv]
          have hOdd : n % 2 = 1 := by omega0
          have hNe : divPolyReduced E x n ≠ 0 :=
            divPolyReduced_odd_ne_zero_of_y_eq_zero E hf0 n n (Nat.le_refl n) hOdd
          exact ⟨(fun h => by cases h), (fun h => False.elim (hNe h))⟩
      · -- Case 2: y ≠ 0 (non-2-torsion)
        match findMinimalZero (.affine x y hOn) n with
        | Or.inl hBZ =>
            have hInv := beforeZero_stepInv hTwo hy0 hBZ n n (Nat.le_refl n) hn (Nat.le_refl n)
            exact ⟨fun h => False.elim (hBZ n hn (Nat.le_refl n) h),
              fun h => False.elim (hInv.1 h)⟩
        | Or.inr ⟨d, hd1, hdN, hZeroD, hBZ⟩ =>
            -- Show d ≥ 3 (1 • P ≠ 0 and 2 • P ≠ 0 since y ≠ 0)
            have hdNe1 : d ≠ 1 := by
              intro h1; subst h1; cases hZeroD
            have hdNe2 : d ≠ 2 := by
              intro h2; subst h2
              have h2y : 2 * y ≠ 0 := ExplicitField.mul_ne_zero hTwo hy0
              have hySum : y + y ≠ 0 := by
                intro h0; apply h2y; calc 2 * y = y + y := by ring1
                  _ = 0 := h0
              rcases Point.add_double_eq hOn hySum with ⟨_, hd⟩
              have hZero' : Point.add (.affine x y hOn) (.affine x y hOn) = .zero := hZeroD
              rw [hd] at hZero'
              cases hZero'
            have hd3 : 3 ≤ d := by omega0
            have hInv : ∀ k, 1 ≤ k → k ≤ d - 1 → StepInv x y hOn k :=
              fun k hk1 hkLe => beforeZero_stepInv hTwo hy0 hBZ (d - 1) k hkLe hk1 hkLe
            -- Prove ψ d = 0 from (d - 1) • P = -P!
            have hPsiD : divPoly E (.affine x y hOn) d = 0 := by
              rcases nsmul_affine_of_ne_zero (hBZ (d - 1) (by omega0) (by omega0)) with
                ⟨xdm1, ydm1, hdm1On, hDm1⟩
              have hSumZero : Point.add (Point.nsmul (d - 1) (.affine x y hOn)) (.affine x y hOn) = .zero := by
                have hSp : (d - 1) + 1 = d := by omega0
                change Point.nsmul ((d - 1) + 1) (.affine x y hOn) = .zero
                rw [hSp]; exact hZeroD
              have hNegEq := Point.eq_neg_of_add_eq_zero hTwo hSumZero
              rw [hDm1] at hNegEq
              have hxEq : xdm1 = x := (Point.affine.inj hNegEq).1
              have hX := (hInv (d - 1) (by omega0) (by omega0)).2 xdm1 ydm1 hdm1On hDm1
              rw [hxEq, show d - 1 - 1 = d - 2 by omega0, show d - 1 + 1 = d by omega0] at hX
              have hProd0 : divPoly E (.affine x y hOn) (d - 2) * divPoly E (.affine x y hOn) d = 0 := by
                calc _ = -(-(divPoly E (.affine x y hOn) (d - 2) * divPoly E (.affine x y hOn) d)) := by ring1
                  _ = -((x - x) * divPoly E (.affine x y hOn) (d - 1) ^ 2) := by rw [← hX]
                  _ = 0 := by ring1
              exact ExplicitField.eq_zero_of_mul_eq_zero_left
                (hInv (d - 2) (by omega0) (by omega0)).1 hProd0
            rcases divPoly_symmetry hTwo hd3 hZeroD hBZ hInv hPsiD with
              ⟨hcNe, haNe, hSym, hPowEq⟩
            set c := divPoly E (.affine x y hOn) (d - 1)
            set a := c * divPoly E (.affine x y hOn) 2 / divPoly E (.affine x y hOn) (d - 2)
            have hShift := divPoly_shift hTwo hy0 hd3 hPsiD rfl haNe hSym hPowEq
            -- Show divPoly E P (q * d + r) = 0 ↔ divPoly E P r = 0 by induction on q!
            have hModZero : ∀ q r : Nat,
                divPoly E (.affine x y hOn) (q * d + r) = 0 ↔ divPoly E (.affine x y hOn) r = 0 := by
              intro q
              induction q with
              | zero =>
                  intro r
                  rw [Nat.zero_mul, Nat.zero_add]
              | succ q ih =>
                  intro r
                  have hSp : (q + 1) * d + r = (q * d + r) + d := by
                    rw [Nat.succ_mul]; omega0
                  rw [hSp, hShift (q * d + r) (q * d + r) (Nat.le_refl _)]
                  have hCoefNe : c * a ^ (q * d + r + 1) ≠ 0 :=
                    ExplicitField.mul_ne_zero hcNe (ExplicitField.pow_ne_zero_of_ne_zero haNe _)
                  have hStepIff :
                      -(c * a ^ (q * d + r + 1) * divPoly E (.affine x y hOn) (q * d + r)) = 0 ↔
                      divPoly E (.affine x y hOn) (q * d + r) = 0 := by
                    constructor
                    · intro h0
                      have h1 : c * a ^ (q * d + r + 1) * divPoly E (.affine x y hOn) (q * d + r) = 0 := by
                        calc _ = -(-(c * a ^ (q * d + r + 1) * divPoly E (.affine x y hOn) (q * d + r))) := by ring1
                          _ = -0 := by rw [h0]
                          _ = 0 := by ring1
                      exact ExplicitField.eq_zero_of_mul_eq_zero_left hCoefNe h1
                    · intro h0; rw [h0]; ring1
                  exact Iff.trans hStepIff (ih r)
            set q := n / d
            set r := n % d
            have hrLt : r < d := Nat.mod_lt n hd1
            have hDiv : n = q * d + r := by
              have hDM := Purelib.Data.Nat.Division.mod_add_div n d
              rw [Nat.add_comm, Nat.mul_comm] at hDM
              exact hDM.symm
            rw [hDiv]
            have hRemIff : divPoly E (.affine x y hOn) r = 0 ↔ r = 0 := by
              constructor
              · intro h0
                by_cases hR : r = 0
                · exact hR
                · exact False.elim ((hInv r (by omega0) (by omega0)).1 h0)
              · intro hR; rw [hR, divPoly_zero]
            have hPsiIff : divPoly E (.affine x y hOn) (q * d + r) = 0 ↔ r = 0 :=
              Iff.trans (hModZero q r) hRemIff
            exact Iff.trans (nsmul_mod_eq_zero_iff hTwo hZeroD hBZ hrLt) hPsiIff.symm

/-- Negation parity of `divPoly`: `divPoly E (-P) n = -divPoly E P n` for even `n`,
and `divPoly E (-P) n = divPoly E P n` for odd `n`. -/
theorem divPoly_neg (E : WeierstrassCurve K) (P : Point E) (n : Nat) :
    divPoly E P.neg n = if n % 2 = 0 then -(divPoly E P n) else divPoly E P n := by
  cases P with
  | zero =>
      dsimp only [Point.neg, divPoly]
      by_cases hEv : n % 2 = 0
      · rw [ite_eq_left hEv]; ring1
      · rw [ite_eq_right hEv]
  | affine x y hOn =>
      dsimp only [Point.neg, divPoly]
      by_cases hEv : n % 2 = 0
      · rw [ite_eq_left hEv, ite_eq_left hEv, ite_eq_left hEv]; ring1
      · rw [ite_eq_right hEv, ite_eq_right hEv, ite_eq_right hEv]

/-- Divisibility closure of division-polynomial zeros: if `d ∣ n` and `divPoly E P d = 0`,
then `divPoly E P n = 0`. -/
theorem divPoly_eq_zero_of_dvd [DecidableEq K] (hTwo : (2 : K) ≠ 0) {E : WeierstrassCurve K}
    (P : Point E) {d n : Nat} (hDvd : d ∣ n) (hd : divPoly E P d = 0) :
    divPoly E P n = 0 :=
  (nsmul_eq_zero_iff_divPoly_eq_zero hTwo P n).mp
    (Point.nsmul_eq_zero_of_dvd hTwo hDvd ((nsmul_eq_zero_iff_divPoly_eq_zero hTwo P d).mpr hd))

end

end Purelib.Curves.Elliptic

