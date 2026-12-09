module

public import Purelib.Algebra.Radical.BallValue
public import Purelib.Algebra.Radical.CharPoly
import Purelib.Algebra.Radical.Continuation
public import Purelib.Algebra.Radical.Elimination
public import Purelib.Algebra.Radical.Syntax
public import Purelib.Data.Fin.Bijection.Derived
public import Purelib.Data.Fin.Bijection.Generated
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.Polynomial.Vieta.Basic
import Purelib.Algebra.Radical.RootTable
import Purelib.Data.Fin.Bijection.Derived.Projection
import Purelib.Data.Fin.Bijection.Derived.RatioKernel
import Purelib.Data.Fin.Bijection.Transposition
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Gaussian.Avoidance
import Purelib.Polynomial.Multivariate.Gaussian.Bounds
import Purelib.Polynomial.Vieta.Loop
import Purelib.Polynomial.Vieta.Monodromy
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Constructive Topological Abel–Ruffini Theorem

Combines algebraic Drazin elimination of arbitrary finite radical formulas,
open-ball regular basepoint selection, certified Vieta root-space loops,
and solvable monodromy of finite integral radical towers to prove the
general nonsolvable-monodromy obstruction theorem, the uniform
`n ≥ 5` Topological Abel–Ruffini theorem, and the quintic corollary.
-/

public section

namespace Purelib.Algebra.Radical.AbelRuffini

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection (Action)
open Purelib.Data.Fin.Bijection.Action (OptionRelated OptionLifts)
open Purelib.Data.Fin.Bijection.Transposition (transposition transposition_forward swapIndices_left)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Field (mul_ne_zero_direct)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_zero normSq_one normSq_mul normSq_neg normSq_pos)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_add_le_two)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct mul_inv_cancel)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Multivariate.Gaussian.Avoidance (avoidBoxes terms_ne_nil_of_ne_zero)
open Purelib.Polynomial.Multivariate.Gaussian.Bounds (normSqBound normSqBound_nonneg normSq_eval_le
  lipschitzSqBound lipschitzSqBound_nonneg normSq_eval_sub_le
  evalBallRadius evalBallRadius_pos normSq_eval_sub_lt_of_ballRadius)
open Purelib.Polynomial.Vieta (vietaCoeffs vietaStep monicCoeff vietaCoeffs_perm vietaCoeffsRing_congr
  vietaSparse eval_vietaSparse discriminantSparse eval_discriminantSparse_ne_zero_iff)
open Purelib.Polynomial.Vieta.Loop (AdjacentSteps rootAt rootAt_zero rootAt_one
  maxRootDisplacementSq maxRootDisplacementSq_ge maxRootDisplacementSq_nonneg
  routeSepBound routeSepBound_pos routeMaxNormSq VietaLoop buildVietaLoop SubdividedTrace)
open Purelib.Polynomial.Vieta.Monodromy (vietaBallRadius vietaBallRadius_pos
  vietaCoeffs_ball_containment standardRoots standardRoots_distinct
  adjacentVietaLoop adjacent_monodromy_full adjacent_monodromy_nonsolvable)
open Purelib.Algebra.Radical
open Purelib.Algebra.Radical.BallValue (ApproxEq IsZero NormSqLe NormSqGe
  ofGaussian zero one add neg sub mul pow ringEval
  approxEq_refl approxEq_symm approxEq_trans
  isZero_of_not_not false_of_normSqLe_and_normSqGe not_isZero_of_normSqGe
  zero_of_mul_zero_of_ne_zero normSq_sub_comm
  mul_sub_mul normSqLe_ofGaussian normSqLe_ofGaussian_sub)
open Purelib.Algebra.Radical.CharPoly (charPoly lowestTermDecomp charPoly_terms_ne_nil)
open Purelib.Algebra.Radical.Elimination
open Purelib.Algebra.Radical.RootTable (prodFin evalPolyBall evalMonicBall
  vietaStepBall vietaCoeffsBall evalMonicBall_vietaCoeffsBall findMatchingRoot
  normSqGe_of_mul_normSqLe)
open Purelib.Algebra.Radical.Continuation

attribute [local irreducible] algElemBound algElemLipA algElemLipV elemGap
  towerMoveCap stepReq

/-! ## Elementary rational, box, and `BallValue` helpers -/

private theorem rat_pos_of_one_le {x : Rational} (h : 1 ≤ x) : 0 < x :=
  lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) h

private theorem rat_nonneg_of_one_le {x : Rational} (h : 1 ≤ x) : 0 ≤ x :=
  (rat_pos_of_one_le h).le

private theorem rat_sq_lt_of_between {x s : Rational} (hs : 0 < s) (hLo : -s < x) (hHi : x < s) :
    x ^ 2 < s ^ 2 := by
  rw [pow_two, pow_two]
  cases Basic.le_total 0 x with
  | inl hx =>
      have h1 : x * x ≤ s * x := mul_le_mul_of_nonneg_right_direct hHi.le hx
      have h2 : s * x < s * s := mul_lt_mul_of_pos_left_direct hs hHi
      exact lt_of_le_of_lt h1 h2
  | inr hx =>
      have hNxNN : 0 ≤ -x := by
        have := sub_nonneg_direct hx
        have hEq : (0 : Rational) - x = -x := by ring1
        rwa [hEq] at this
      have hNxLt : -x < s := by
        have hDiff : 0 < x - (-s) := (Basic.lt_iff_zero_lt_sub _ _).mp hLo
        have hEq : s - (-x) = x - (-s) := by ring1
        exact (Basic.lt_iff_zero_lt_sub _ _).mpr (by rwa [hEq])
      have h1 : (-x) * (-x) ≤ s * (-x) := mul_le_mul_of_nonneg_right_direct hNxLt.le hNxNN
      have h2 : s * (-x) < s * s := mul_lt_mul_of_pos_left_direct hs hNxLt
      have hSq : x * x = (-x) * (-x) := by ring1
      rw [hSq]; exact lt_of_le_of_lt h1 h2

/-- Axis-aligned rational square box centered at `z` with half-side `s > 0`. -/
@[expose] def squareBox (z : Canonical) {s : Rational} (hs : 0 < s) : Box :=
  ⟨z.re - s, z.re + s, z.im - s, z.im + s,
    by
      apply le_of_sub_nonneg_direct
      have hEq : (z.re + s) - (z.re - s) = 2 * s := by ring1
      rw [hEq]; exact mul_nonneg_direct (by decide +kernel) hs.le,
    by
      apply le_of_sub_nonneg_direct
      have hEq : (z.im + s) - (z.im - s) = 2 * s := by ring1
      rw [hEq]; exact mul_nonneg_direct (by decide +kernel) hs.le⟩

/-- `squareBox z hs` has strictly positive width and height. -/
theorem squareBox_proper (z : Canonical) {s : Rational} (hs : 0 < s) :
    (squareBox z hs).Proper := by
  constructor
  · apply (Basic.lt_iff_zero_lt_sub _ _).mpr
    change 0 < (z.re + s) - (z.re - s)
    have hEq : (z.re + s) - (z.re - s) = 2 * s := by ring1
    rw [hEq]; exact mul_pos_direct (by decide +kernel) hs
  · apply (Basic.lt_iff_zero_lt_sub _ _).mpr
    change 0 < (z.im + s) - (z.im - s)
    have hEq : (z.im + s) - (z.im - s) = 2 * s := by ring1
    rw [hEq]; exact mul_pos_direct (by decide +kernel) hs

/-- Every point strictly inside `squareBox z hs` satisfies `normSq (w - z) < 2 * s ^ 2`. -/
theorem normSq_sub_lt_of_squareBox {z w : Canonical} {s : Rational} (hs : 0 < s)
    (hIn : (squareBox z hs).StrictContains w) : normSq (w - z) < 2 * s ^ 2 := by
  obtain ⟨hxL, hxU, hyL, hyU⟩ := hIn
  have hReLo : -s < w.re - z.re := by
    have h := (Basic.lt_iff_zero_lt_sub _ _).mp hxL
    have hEq : (w.re - z.re) - (-s) = w.re - (z.re - s) := by ring1
    exact (Basic.lt_iff_zero_lt_sub _ _).mpr (by rwa [hEq])
  have hReHi : w.re - z.re < s := by
    have h := (Basic.lt_iff_zero_lt_sub _ _).mp hxU
    have hEq : s - (w.re - z.re) = (z.re + s) - w.re := by ring1
    exact (Basic.lt_iff_zero_lt_sub _ _).mpr (by rwa [hEq])
  have hImLo : -s < w.im - z.im := by
    have h := (Basic.lt_iff_zero_lt_sub _ _).mp hyL
    have hEq : (w.im - z.im) - (-s) = w.im - (z.im - s) := by ring1
    exact (Basic.lt_iff_zero_lt_sub _ _).mpr (by rwa [hEq])
  have hImHi : w.im - z.im < s := by
    have h := (Basic.lt_iff_zero_lt_sub _ _).mp hyU
    have hEq : s - (w.im - z.im) = (z.im + s) - w.im := by ring1
    exact (Basic.lt_iff_zero_lt_sub _ _).mpr (by rwa [hEq])
  have hReSq := rat_sq_lt_of_between hs hReLo hReHi
  have hImSq := rat_sq_lt_of_between hs hImLo hImHi
  change (w.re - z.re) ^ 2 + (w.im - z.im) ^ 2 < 2 * s ^ 2
  have hSum : (w.re - z.re) ^ 2 + (w.im - z.im) ^ 2 < s ^ 2 + s ^ 2 :=
    add_lt_add_direct hReSq hImSq
  have h2 : s ^ 2 + s ^ 2 = 2 * s ^ 2 := by ring1
  rwa [h2] at hSum

/-- Half-side `min (1/4) (r/4)` fitting a square box strictly inside an open disk of squared radius `r`. -/
@[expose] def sideForRadius (r : Rational) : Rational :=
  min (1 / 4) (r / 4)

/-- `sideForRadius r` is strictly positive whenever `0 < r`. -/
theorem sideForRadius_pos {r : Rational} (hr : 0 < r) : 0 < sideForRadius r :=
  Basic.lt_min (by decide +kernel) (div_pos_direct hr (by decide +kernel))

/-- `2 * (sideForRadius r) ^ 2 ≤ r` whenever `0 < r`. -/
theorem two_mul_sideForRadius_sq_le {r : Rational} (hr : 0 < r) :
    2 * sideForRadius r ^ 2 ≤ r := by
  have hsPos := sideForRadius_pos hr
  have h1 : sideForRadius r ≤ 1 / 4 := Basic.min_le_left _ _
  have h2 : sideForRadius r ≤ r / 4 := Basic.min_le_right _ _
  have hSq : sideForRadius r ^ 2 ≤ (1 / 4) * (r / 4) := by
    rw [pow_two]; exact mul_le_mul_direct h1 h2 hsPos.le (by decide +kernel)
  have hConst : 2 * ((1 / 4 : Rational) * (r / 4)) = r / 8 := by
    rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, div_eq_mul_inv_direct]
    have hC : (2 : Rational) * ((1 * (4 : Rational)⁻¹) * (4 : Rational)⁻¹) = (8 : Rational)⁻¹ := by decide +kernel
    calc 2 * (1 * (4 : Rational)⁻¹ * (r * (4 : Rational)⁻¹))
        = (2 * ((1 * (4 : Rational)⁻¹) * (4 : Rational)⁻¹)) * r := by ring1
    _ = (8 : Rational)⁻¹ * r := by rw [hC]
    _ = r * (8 : Rational)⁻¹ := by ring1
  have h8Le : r / 8 ≤ r := by
    rw [div_eq_mul_inv_direct]
    calc r * (8 : Rational)⁻¹ ≤ r * 1 := mul_le_mul_of_nonneg_left_direct (by decide +kernel) hr.le
    _ = r := by ring1
  calc 2 * sideForRadius r ^ 2 ≤ 2 * ((1 / 4) * (r / 4)) :=
        mul_le_mul_of_nonneg_left_direct hSq (by decide +kernel)
  _ = r / 8 := hConst
  _ ≤ r := h8Le

private theorem two_mul_quarter_add_quarter (x : Rational) : 2 * (x / 4 + x / 4) = x := by
  rw [div_eq_mul_inv_direct]
  have hC : (2 : Rational) * ((4 : Rational)⁻¹ + (4 : Rational)⁻¹) = 1 := by decide +kernel
  calc 2 * (x * (4 : Rational)⁻¹ + x * (4 : Rational)⁻¹)
      = (2 * ((4 : Rational)⁻¹ + (4 : Rational)⁻¹)) * x := by ring1
  _ = 1 * x := by rw [hC]
  _ = x := by ring1

private theorem half_lt_self {x : Rational} (hx : 0 < x) : x / 2 < x := by
  rw [div_eq_mul_inv_direct]
  calc x * (2 : Rational)⁻¹ = (2 : Rational)⁻¹ * x := by ring1
  _ < 1 * x := mul_lt_mul_of_pos_right_direct (by decide +kernel) hx
  _ = x := by ring1

private theorem normSq_sub_triangle_quarter {u v w : Canonical} {r : Rational}
    (h1 : normSq (u - v) < r / 4) (h2 : normSq (v - w) < r / 4) : normSq (u - w) < r := by
  have hSplit : u - w = (u - v) + (v - w) := by ring1
  rw [hSplit]
  have hSumLt : normSq (u - v) + normSq (v - w) < r / 4 + r / 4 := add_lt_add_direct h1 h2
  have hM := mul_lt_mul_of_pos_left_direct (by decide +kernel : (0 : Rational) < 2) hSumLt
  rw [two_mul_quarter_add_quarter r] at hM
  exact lt_of_le_of_lt (normSq_add_le_two _ _) hM

/-! ## Open-ball regular Vieta basepoint selection -/

/-- For ANY degree `n : Nat`, ANY nonzero exceptional polynomial `E`, ANY center `center`, and ANY
`radius > 0`, constructively select a distinct Gaussian-rational root tuple `p` whose Vieta
coefficients lie strictly inside `B(center, radius)` and satisfy `E.eval (vietaCoeffs p) ≠ 0`. -/
def regular_vieta_point_in_ball : {n : Nat} → (E : BasePoly n) → E ≠ 0 →
    (center : Fin n → Canonical) → {radius : Rational} → 0 < radius →
    { p : Fin n → Canonical //
        (∀ i j : Fin n, i ≠ j → p i ≠ p j) ∧
        E.eval (vietaCoeffs p) ≠ 0 ∧
        (∀ j : Fin n, normSq (vietaCoeffs p j - center j) < radius) }
  | 0, E, hENz, _, _, _ => by
      let res := avoidBoxes E (terms_ne_nil_of_ne_zero hENz) Fin.elim0 (fun i => Fin.elim0 i)
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_, fun j => Fin.elim0 j⟩
      have hEq : E.eval (vietaCoeffs Fin.elim0) = E.eval res.val :=
        E.eval_congr _ _ (fun i => Fin.elim0 i)
      rw [hEq]
      exact res.property.2
  | n + 1, E, hENz, center, radius, hRad => by
      have hRad4 : 0 < radius / 4 := div_pos_direct hRad (by decide +kernel)
      let sA := sideForRadius (radius / 4)
      have hsA : 0 < sA := sideForRadius_pos hRad4
      let aBoxes : Fin (n + 1) → Box := fun j => squareBox (center j) hsA
      let a1Res := avoidBoxes E (terms_ne_nil_of_ne_zero hENz) aBoxes (fun j => squareBox_proper (center j) hsA)
      let a1 := a1Res.val
      have ha1Near : ∀ j : Fin (n + 1), normSq (a1 j - center j) < radius / 4 := fun j =>
        lt_of_lt_of_le (normSq_sub_lt_of_squareBox hsA (a1Res.property.1 j))
          (two_mul_sideForRadius_sq_le hRad4)
      have ha1Ne : E.eval a1 ≠ 0 := a1Res.property.2
      have hE1Pos : 0 < normSq (E.eval a1) := normSq_pos ha1Ne
      have hE1Half : 0 < normSq (E.eval a1) / 2 := div_pos_direct hE1Pos (by decide +kernel)
      let rE := evalBallRadius E a1 (normSq (E.eval a1) / 2)
      have hrE : 0 < rE := evalBallRadius_pos E a1 hE1Half
      let eps := min (radius / 4) rE
      have hEps : 0 < eps := Basic.lt_min hRad4 hrE
      have hEps4 : 0 < eps / 4 := div_pos_direct hEps (by decide +kernel)
      let cRes := RootTable.sampleNearVieta (Nat.succ_pos n) a1 hEps4
      let c := cRes.val
      have hcNear : ∀ j : Fin (n + 1), normSq (vietaCoeffs c j - a1 j) < eps / 4 := cRes.property
      let rRoot := vietaBallRadius c (eps / 4)
      have hrRoot : 0 < rRoot := vietaBallRadius_pos c hEps4
      let sR := sideForRadius rRoot
      have hsR : 0 < sR := sideForRadius_pos hrRoot
      let rBoxes : Fin (n + 1) → Box := fun k => squareBox (c k) hsR
      have hDiscNe : (discriminantSparse (n + 1)).terms ≠ [] := by
        apply terms_ne_nil_of_ne_zero
        intro hZero
        have hEvalNe : (discriminantSparse (n + 1)).eval (standardRoots (n + 1)) ≠ 0 :=
          (eval_discriminantSparse_ne_zero_iff (standardRoots (n + 1))).mpr (standardRoots_distinct (n + 1))
        rw [hZero, Sparse.eval_zero] at hEvalNe
        exact hEvalNe rfl
      let pRes := avoidBoxes (discriminantSparse (n + 1)) hDiscNe rBoxes (fun k => squareBox_proper (c k) hsR)
      let p := pRes.val
      have hpDist : ∀ i j : Fin (n + 1), i ≠ j → p i ≠ p j :=
        (eval_discriminantSparse_ne_zero_iff p).mp pRes.property.2
      have hpNearC : ∀ k : Fin (n + 1), normSq (p k - c k) ≤ rRoot := fun k =>
        (lt_of_lt_of_le (normSq_sub_lt_of_squareBox hsR (pRes.property.1 k))
          (two_mul_sideForRadius_sq_le hrRoot)).le
      have hVpNearVc : ∀ j : Fin (n + 1), normSq (vietaCoeffs p j - vietaCoeffs c j) < eps / 4 :=
        vietaCoeffs_ball_containment c hEps4 p hpNearC
      have hVpNearA1 : ∀ j : Fin (n + 1), normSq (vietaCoeffs p j - a1 j) < eps := fun j =>
        normSq_sub_triangle_quarter (hVpNearVc j) (hcNear j)
      have hEpNe : E.eval (vietaCoeffs p) ≠ 0 := by
        intro hZ
        have hDiffLt : normSq (E.eval (vietaCoeffs p) - E.eval a1) < normSq (E.eval a1) / 2 :=
          normSq_eval_sub_lt_of_ballRadius E a1 hE1Half (vietaCoeffs p)
            (fun j => (hVpNearA1 j).le.trans (Basic.min_le_right _ _))
        have hZeroSub : (0 : Canonical) - E.eval a1 = -(E.eval a1) := by ring1
        rw [hZ, hZeroSub, normSq_neg] at hDiffLt
        exact lt_irrefl _ (lt_trans hDiffLt (half_lt_self hE1Pos))
      have hVpNearCenter : ∀ j : Fin (n + 1), normSq (vietaCoeffs p j - center j) < radius := fun j =>
        normSq_sub_triangle_quarter (lt_of_lt_of_le (hVpNearA1 j) (Basic.min_le_left _ _)) (ha1Near j)
      exact ⟨p, hpDist, hEpNe, hVpNearCenter⟩

/-! ## Bridging `evalGenericMonic`, `evalMonicBall`, and Vieta root factorization -/

private def sumFinLeftAux {m : Nat} (f : Fin m → BallValue) : (k : Nat) → k ≤ m → BallValue
  | 0, _ => zero
  | k + 1, hk => add (sumFinLeftAux f k (Nat.le_of_succ_le hk)) (f ⟨k, hk⟩)

private theorem sumFinLeftAux_succ_pull {m : Nat} (f : Fin (m + 1) → BallValue) :
    (k : Nat) → (hk : k ≤ m) →
    ApproxEq (sumFinLeftAux f (k + 1) (Nat.succ_le_succ hk))
      (add (f 0) (sumFinLeftAux (fun i : Fin m => f i.succ) k hk))
  | 0, _ => by
      change ApproxEq (add zero (f 0)) (add (f 0) zero)
      exact approxEq_trans (BallValue.zero_add (f 0)) (approxEq_symm (ringEval.add_zero (f 0)))
  | k + 1, hk => by
      have ih := sumFinLeftAux_succ_pull f k (Nat.le_of_succ_le hk)
      change ApproxEq
        (add (sumFinLeftAux f (k + 1) (Nat.succ_le_succ (Nat.le_of_succ_le hk))) (f ⟨k + 1, Nat.succ_le_succ hk⟩))
        (add (f 0) (add (sumFinLeftAux (fun i : Fin m => f i.succ) k (Nat.le_of_succ_le hk))
          (f ⟨k + 1, Nat.succ_le_succ hk⟩)))
      exact approxEq_trans (BallValue.add_congr ih (approxEq_refl _)) (BallValue.add_assoc _ _ _)

private theorem sumFinLeftAux_eqv_sumFin : {m : Nat} → (f : Fin m → BallValue) →
    ApproxEq (sumFinLeftAux f m (Nat.le_refl m)) (ringEval.sumFin f)
  | 0, _ => approxEq_refl zero
  | m + 1, f => by
      have hPull := sumFinLeftAux_succ_pull f m (Nat.le_refl m)
      have ih := sumFinLeftAux_eqv_sumFin (fun i : Fin m => f i.succ)
      exact approxEq_trans hPull (BallValue.add_congr (approxEq_refl (f 0)) ih)

private theorem evalGenericMonicAux_eqv_sumFinLeftAux {n : Nat} (a : Fin n → Canonical) (z : BallValue) :
    (k : Nat) → (hk : k ≤ n) →
    ApproxEq (evalGenericMonicAux ringEval a z k)
      (sumFinLeftAux (fun j : Fin n => mul (ofGaussian (a j)) (pow z j.val)) k hk)
  | 0, _ => approxEq_refl zero
  | k + 1, hk => by
      have ih := evalGenericMonicAux_eqv_sumFinLeftAux a z k (Nat.le_of_succ_le hk)
      change ApproxEq (if h : k < n then add (evalGenericMonicAux ringEval a z k)
          (mul (ofGaussian (a ⟨k, h⟩)) (pow z k)) else _) _
      rw [dite_eq_left (Nat.lt_of_succ_le hk)]
      exact BallValue.add_congr ih (approxEq_refl _)

/-- `evalGenericMonic ringEval a z` agrees with `RootTable.evalMonicBall (fun j => ofGaussian (a j)) z`. -/
private theorem evalGenericMonic_eqv_evalMonicBall {n : Nat} (a : Fin n → Canonical) (z : BallValue) :
    ApproxEq (evalGenericMonic ringEval a z) (evalMonicBall (fun j => ofGaussian (a j)) z) :=
  BallValue.add_congr (approxEq_refl (pow z n))
    (approxEq_trans (evalGenericMonicAux_eqv_sumFinLeftAux a z n (Nat.le_refl n))
      (sumFinLeftAux_eqv_sumFin _))

private theorem vietaStepBall_ofGaussian : {m : Nat} → (r : Canonical) → (c : Fin m → Canonical) →
    (cBall : Fin m → BallValue) → (∀ j, ApproxEq (cBall j) (ofGaussian (c j))) →
    ∀ k : Fin (m + 1), ApproxEq (vietaStepBall (ofGaussian r) cBall k) (ofGaussian (vietaStep r c k))
  | 0, r, c, cBall, _, k => by
      have hk0 : k.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt)
      unfold vietaStepBall vietaStep monicCoeff
      rw [dite_eq_left hk0, ite_eq_left hk0, hk0, dite_eq_right (Nat.lt_irrefl 0), ite_eq_left rfl]
      have h0 : (0 : Canonical) - r * 1 = -r := by ring1
      rw [h0]
      exact approxEq_symm (BallValue.ofGaussian_neg r)
  | m' + 1, r, c, cBall, hc, k => by
      unfold vietaStepBall vietaStep monicCoeff
      by_cases h0 : k.val = 0
      · rw [dite_eq_left h0, ite_eq_left h0, h0, dite_eq_left (Nat.zero_lt_succ m')]
        have hEq : (0 : Canonical) - r * c ⟨0, Nat.zero_lt_succ m'⟩ = -(r * c ⟨0, Nat.zero_lt_succ m'⟩) := by ring1
        rw [hEq]
        exact approxEq_trans (BallValue.neg_congr (BallValue.mul_congr (approxEq_refl _) (hc ⟨0, Nat.zero_lt_succ m'⟩)))
          (approxEq_trans (BallValue.neg_congr (approxEq_symm (BallValue.ofGaussian_mul r _)))
            (approxEq_symm (BallValue.ofGaussian_neg _)))
      · rw [dite_eq_right h0, ite_eq_right h0]
        by_cases hTop : k.val = m' + 1
        · rw [dite_eq_left hTop]
          have hSub : k.val - 1 = m' := by omega0
          have hSubLt : k.val - 1 < m' + 1 := by omega0
          rw [dite_eq_left hSubLt, dite_eq_right (by omega0 : ¬ k.val < m' + 1), ite_eq_left hTop]
          have hIdxEq : (⟨k.val - 1, hSubLt⟩ : Fin (m' + 1)) = ⟨m', Nat.lt_succ_self m'⟩ := Fin.ext hSub
          rw [hIdxEq]
          have hEq : c ⟨m', Nat.lt_succ_self m'⟩ - r * 1 = c ⟨m', Nat.lt_succ_self m'⟩ + -r := by ring1
          rw [hEq]
          exact approxEq_trans
            (BallValue.add_congr (hc ⟨m', Nat.lt_succ_self m'⟩) (approxEq_symm (BallValue.ofGaussian_neg r)))
            (approxEq_symm (BallValue.ofGaussian_add _ _))
        · rw [dite_eq_right hTop]
          have hLt : k.val < m' + 1 := by have := k.isLt; omega0
          have hSubLt : k.val - 1 < m' + 1 := by omega0
          rw [dite_eq_left hSubLt, dite_eq_left hLt]
          have hEq : c ⟨k.val - 1, hSubLt⟩ - r * c ⟨k.val, hLt⟩ =
              c ⟨k.val - 1, hSubLt⟩ + -(r * c ⟨k.val, hLt⟩) := by ring1
          rw [hEq]
          have hMul : ApproxEq (mul (ofGaussian r) (cBall ⟨k.val, hLt⟩)) (ofGaussian (r * c ⟨k.val, hLt⟩)) :=
            approxEq_trans (BallValue.mul_congr (approxEq_refl _) (hc ⟨k.val, hLt⟩))
              (approxEq_symm (BallValue.ofGaussian_mul _ _))
          exact approxEq_trans
            (BallValue.add_congr (hc ⟨k.val - 1, hSubLt⟩)
              (approxEq_trans (BallValue.neg_congr hMul) (approxEq_symm (BallValue.ofGaussian_neg _))))
            (approxEq_symm (BallValue.ofGaussian_add _ _))

/-- `vietaCoeffsBall` on embedded Gaussian-rational roots matches `ofGaussian ∘ vietaCoeffs`. -/
private theorem vietaCoeffsBall_ofGaussian : {m : Nat} → (r : Fin m → Canonical) →
    ∀ j : Fin m, ApproxEq (vietaCoeffsBall (fun k => ofGaussian (r k)) j) (ofGaussian (vietaCoeffs r j))
  | 0, _, j => Fin.elim0 j
  | _ + 1, r, j =>
      vietaStepBall_ofGaussian (r 0) (vietaCoeffs fun k => r k.succ)
        (vietaCoeffsBall fun k => ofGaussian (r k.succ))
        (vietaCoeffsBall_ofGaussian fun k => r k.succ) j

private theorem evalMonicBall_vietaCoeffs {n : Nat} (r : Fin n → Canonical) (z : BallValue) :
    ApproxEq (evalMonicBall (fun j => ofGaussian (vietaCoeffs r j)) z)
      (prodFin fun k => sub z (ofGaussian (r k))) := by
  have hC : ApproxEq (evalMonicBall (fun j => ofGaussian (vietaCoeffs r j)) z)
      (evalMonicBall (vietaCoeffsBall fun k => ofGaussian (r k)) z) :=
    BallValue.add_congr (approxEq_refl _)
      (ringEval.sumFin_congr fun j =>
        BallValue.mul_congr (approxEq_symm (vietaCoeffsBall_ofGaussian r j)) (approxEq_refl _))
  exact approxEq_trans hC (evalMonicBall_vietaCoeffsBall (fun k => ofGaussian (r k)) z)

private theorem prodFin_zero_of_factor_zero : {m : Nat} → (f : Fin m → BallValue) →
    (k : Fin m) → IsZero (f k) → IsZero (prodFin f)
  | 0, _, k, _ => Fin.elim0 k
  | _ + 1, f, k, hk => by
      refine Fin.cases ?_ ?_ k hk
      · intro h0
        exact approxEq_trans (BallValue.mul_congr h0 (approxEq_refl _)) (ringEval.zero_mul _)
      · intro k' hk'
        exact approxEq_trans (BallValue.mul_congr (approxEq_refl _)
          (prodFin_zero_of_factor_zero (fun i => f i.succ) k' hk')) (ringEval.mul_zero _)

private theorem evalMonicBall_vietaCoeffs_at_root {n : Nat} (r : Fin n → Canonical) (k : Fin n) :
    IsZero (evalMonicBall (fun j => ofGaussian (vietaCoeffs r j)) (ofGaussian (r k))) :=
  approxEq_trans (evalMonicBall_vietaCoeffs r (ofGaussian (r k)))
    (prodFin_zero_of_factor_zero (fun i => sub (ofGaussian (r k)) (ofGaussian (r i))) k
      (BallValue.sub_self (ofGaussian (r k))))

private theorem isZero_evalGenericMonic_of_approxEq_vietaRoot {n : Nat} (p : Fin n → Canonical)
    (k : Fin n) {z : BallValue} (hz : ApproxEq z (ofGaussian (p k))) :
    IsZero (evalGenericMonic ringEval (vietaCoeffs p) z) :=
  approxEq_trans (evalGenericMonic_eqv_evalMonicBall (vietaCoeffs p) z)
    (approxEq_trans (evalMonicBall_vietaCoeffs p z)
      (prodFin_zero_of_factor_zero (fun i => sub z (ofGaussian (p i))) k
        (approxEq_trans (BallValue.sub_congr hz (approxEq_refl _)) (BallValue.sub_self _))))

private theorem normSqGe_ofGaussian_sub {c1 c2 : Canonical} {b : Rational}
    (h : b ≤ normSq (c1 - c2)) : NormSqGe (sub (ofGaussian c1) (ofGaussian c2)) b := by
  have hEq : ApproxEq (ofGaussian (c1 - c2)) (sub (ofGaussian c1) (ofGaussian c2)) := by
    rw [Purelib.Data.Gaussian.Basic.sub_eq_add_neg]
    exact approxEq_trans (BallValue.ofGaussian_add c1 (-c2))
      (BallValue.add_congr (approxEq_refl _) (BallValue.ofGaussian_neg c2))
  apply BallValue.NormSqGe.congr hEq
  intro tol hTol
  refine ⟨1, by decide +kernel, fun _ _ _ => ?_⟩
  change b ≤ normSq (c1 - c2) + tol
  calc b ≤ normSq (c1 - c2) := h
  _ = normSq (c1 - c2) + 0 := by ring1
  _ ≤ normSq (c1 - c2) + tol := add_le_add_direct (le_refl _) hTol.le

private theorem normSq_le_of_normSqLe_ofGaussian {c : Canonical} {B : Rational}
    (h : NormSqLe (ofGaussian c) B) : normSq c ≤ B := by
  cases Basic.le_total (normSq c) B with
  | inl hLe => exact hLe
  | inr hGe =>
      by_cases hEq : normSq c = B
      · rw [hEq]
      · have hGt : B < normSq c := lt_of_le_of_ne hGe (Ne.symm hEq)
        have hTol : 0 < (normSq c - B) / 2 :=
          div_pos_direct ((Basic.lt_iff_zero_lt_sub _ _).mp hGt) (by decide +kernel)
        obtain ⟨δ, hδ, hBound⟩ := h ((normSq c - B) / 2) hTol
        have hAt := hBound δ hδ (le_refl δ)
        change normSq c ≤ B + (normSq c - B) / 2 at hAt
        have hLt : B + (normSq c - B) / 2 < normSq c := by
          apply (Basic.lt_iff_zero_lt_sub _ _).mpr
          have hId : normSq c - (B + (normSq c - B) / 2) = (normSq c - B) / 2 := by
            rw [div_eq_mul_inv_direct]
            have hC : (1 : Rational) - (2 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide +kernel
            calc normSq c - (B + (normSq c - B) * (2 : Rational)⁻¹)
                = (normSq c - B) * (1 - (2 : Rational)⁻¹) := by ring1
            _ = (normSq c - B) * (2 : Rational)⁻¹ := by rw [hC]
          rw [hId]; exact hTol
        exact False.elim (lt_irrefl _ (lt_of_le_of_lt hAt hLt))

private def findMatchingVietaRoot {n : Nat} (r : Fin n → Canonical) {sep : Rational} (hSepPos : 0 < sep)
    (hSep : ∀ i j : Fin n, i ≠ j → sep ≤ normSq (r i - r j)) (z : BallValue)
    (hz : IsZero (evalGenericMonic ringEval (vietaCoeffs r) z)) :
    { k : Fin n // ApproxEq z (ofGaussian (r k)) } :=
  findMatchingRoot (fun j => ofGaussian (vietaCoeffs r j)) (fun k => ofGaussian (r k))
    hSepPos (evalMonicBall_vietaCoeffs_at_root r)
    (fun i j hNe => normSqGe_ofGaussian_sub (hSep i j hNe))
    z (approxEq_trans (approxEq_symm (evalGenericMonic_eqv_evalMonicBall (vietaCoeffs r) z)) hz)

/-! ## Uniform finite minima and Gaussian-inverse bounds -/

private def finMinRat : {m : Nat} → Rational → (Fin m → Rational) → Rational
  | 0, init, _ => init
  | _ + 1, init, f => min (f 0) (finMinRat init fun i => f i.succ)

private theorem finMinRat_pos : {m : Nat} → {init : Rational} → (f : Fin m → Rational) →
    0 < init → (∀ i, 0 < f i) → 0 < finMinRat init f
  | 0, _, _, hI, _ => hI
  | _ + 1, _, f, hI, hf => Basic.lt_min (hf 0) (finMinRat_pos (fun i => f i.succ) hI (fun i => hf i.succ))

private theorem finMinRat_le_init : {m : Nat} → (init : Rational) → (f : Fin m → Rational) →
    finMinRat init f ≤ init
  | 0, init, _ => le_refl init
  | _ + 1, init, f => (Basic.min_le_right _ _).trans (finMinRat_le_init init fun i => f i.succ)

private theorem finMinRat_le : {m : Nat} → (init : Rational) → (f : Fin m → Rational) →
    (i : Fin m) → finMinRat init f ≤ f i
  | 0, _, _, i => Fin.elim0 i
  | _ + 1, init, f, i =>
      Fin.cases (Basic.min_le_left _ _)
        (fun j => (Basic.min_le_right _ _).trans (finMinRat_le init (fun k => f k.succ) j)) i

private def minDistinctSepAux {n : Nat} (p : Fin n → Canonical) (i : Fin n) : Nat → Rational
  | 0 => 1
  | k + 1 =>
      let prev := minDistinctSepAux p i k
      if hk : k < n then
        if i.val = k then prev else min prev (normSq (p i - p ⟨k, hk⟩))
      else prev

private theorem minDistinctSepAux_pos {n : Nat} (p : Fin n → Canonical)
    (hp : ∀ a b : Fin n, a ≠ b → p a ≠ p b) (i : Fin n) :
    (k : Nat) → 0 < minDistinctSepAux p i k
  | 0 => by change (0 : Rational) < 1; decide +kernel
  | k + 1 => by
      change 0 < if hk : k < n then
        if i.val = k then minDistinctSepAux p i k else min (minDistinctSepAux p i k) (normSq (p i - p ⟨k, hk⟩))
        else minDistinctSepAux p i k
      by_cases hk : k < n
      · rw [dite_eq_left hk]
        by_cases heq : i.val = k
        · rw [ite_eq_left heq]; exact minDistinctSepAux_pos p hp i k
        · rw [ite_eq_right heq]
          have hNeIdx : i ≠ ⟨k, hk⟩ := fun h => heq (congrArg Fin.val h)
          have hSubNe : p i - p ⟨k, hk⟩ ≠ 0 := fun hZ => hp i ⟨k, hk⟩ hNeIdx (by
            have hId : p i = (p i - p ⟨k, hk⟩) + p ⟨k, hk⟩ := by ring1
            rw [hId, hZ]; ring1)
          exact Basic.lt_min (minDistinctSepAux_pos p hp i k) (normSq_pos hSubNe)
      · rw [dite_eq_right hk]; exact minDistinctSepAux_pos p hp i k

private theorem minDistinctSepAux_le {n : Nat} (p : Fin n → Canonical) (i : Fin n) :
    (k : Nat) → ∀ j : Fin n, j.val < k → i ≠ j → minDistinctSepAux p i k ≤ normSq (p i - p j)
  | 0, _, hj, _ => False.elim (Nat.not_lt_zero _ hj)
  | k + 1, j, hj, hNe => by
      change (if hk : k < n then
        if i.val = k then minDistinctSepAux p i k else min (minDistinctSepAux p i k) (normSq (p i - p ⟨k, hk⟩))
        else minDistinctSepAux p i k) ≤ _
      by_cases hk : k < n
      · rw [dite_eq_left hk]
        by_cases hjEq : j.val = k
        · have hjFin : j = ⟨k, hk⟩ := Fin.ext hjEq
          subst hjFin
          have hNeVal : i.val ≠ k := fun h => hNe (Fin.ext h)
          rw [ite_eq_right hNeVal]
          exact Basic.min_le_right _ _
        · have hPrev := minDistinctSepAux_le p i k j (by omega0) hNe
          by_cases heq : i.val = k
          · rw [ite_eq_left heq]; exact hPrev
          · rw [ite_eq_right heq]; exact (Basic.min_le_left _ _).trans hPrev
      · rw [dite_eq_right hk]
        exact minDistinctSepAux_le p i k j (by omega0) hNe

private def minDistinctSep {n : Nat} (p : Fin n → Canonical) : Rational :=
  finMinRat 1 fun i => minDistinctSepAux p i n

private theorem minDistinctSep_pos {n : Nat} (p : Fin n → Canonical)
    (hp : ∀ a b : Fin n, a ≠ b → p a ≠ p b) : 0 < minDistinctSep p :=
  finMinRat_pos _ (by decide +kernel) fun i => minDistinctSepAux_pos p hp i n

private theorem minDistinctSep_le {n : Nat} (p : Fin n → Canonical) {i j : Fin n} (hNe : i ≠ j) :
    minDistinctSep p ≤ normSq (p i - p j) :=
  (finMinRat_le 1 _ i).trans (minDistinctSepAux_le p i n j j.isLt hNe)

private theorem normSq_inv_le {c : Canonical} {m : Rational} (hm : 0 < m) (hc : m ≤ normSq c) :
    normSq (c⁻¹) ≤ 1 / m := by
  have hcNe : c ≠ 0 := fun hZ => by
    rw [hZ, normSq_zero] at hc
    exact lt_irrefl _ (lt_of_lt_of_le hm hc)
  have hProd : normSq c * normSq (c⁻¹) = 1 := by
    rw [← normSq_mul, Canonical.mul_inv_cancel c hcNe, normSq_one]
  apply (le_div_iff_pos hm).mpr
  calc normSq (c⁻¹) * m = m * normSq (c⁻¹) := by ring1
  _ ≤ normSq c * normSq (c⁻¹) := mul_le_mul_of_nonneg_right_direct hc (normSq_nonneg _)
  _ = 1 := hProd

private theorem normSq_inv_sub_inv_le {c1 c2 : Canonical} {m d : Rational}
    (hm : 0 < m) (h1 : m ≤ normSq c1) (h2 : m ≤ normSq c2) (hDiff : normSq (c1 - c2) ≤ d) :
    normSq (c2⁻¹ - c1⁻¹) ≤ d / (m * m) := by
  have hc1Ne : c1 ≠ 0 := fun hZ => by rw [hZ, normSq_zero] at h1; exact lt_irrefl _ (lt_of_lt_of_le hm h1)
  have hc2Ne : c2 ≠ 0 := fun hZ => by rw [hZ, normSq_zero] at h2; exact lt_irrefl _ (lt_of_lt_of_le hm h2)
  have hId : c2⁻¹ - c1⁻¹ = (c1 - c2) * (c1⁻¹ * c2⁻¹) := by
    have ha := Canonical.mul_inv_cancel c1 hc1Ne
    have hb := Canonical.mul_inv_cancel c2 hc2Ne
    calc c2⁻¹ - c1⁻¹ = (c1 * c1⁻¹) * c2⁻¹ - c1⁻¹ * (c2 * c2⁻¹) := by rw [ha, hb]; ring1
    _ = (c1 - c2) * (c1⁻¹ * c2⁻¹) := by ring1
  have hInv1 := normSq_inv_le hm h1
  have hInv2 := normSq_inv_le hm h2
  have hInvPos : (0 : Rational) < 1 / m := div_pos_direct (by decide +kernel) hm
  have hInvProd : normSq (c1⁻¹ * c2⁻¹) ≤ (1 / m) * (1 / m) := by
    rw [normSq_mul]
    exact mul_le_mul_direct hInv1 hInv2 (normSq_nonneg _) hInvPos.le
  have hEqDiv : d * ((1 / m) * (1 / m)) = d / (m * m) := by
    have hmNe : m ≠ 0 := hm.ne'
    have hCancel : (m * m) * ((1 / m) * (1 / m)) = 1 := by
      rw [div_eq_mul_inv_direct]
      have hM : m * m⁻¹ = 1 := mul_inv_cancel m hmNe
      calc (m * m) * ((1 * m⁻¹) * (1 * m⁻¹)) = (m * m⁻¹) * (m * m⁻¹) := by ring1
      _ = 1 * 1 := by rw [hM]
      _ = 1 := by ring1
    apply le_antisymm
    · apply (le_div_iff_pos (mul_pos_direct hm hm)).mpr
      have hE : d * ((1 / m) * (1 / m)) * (m * m) = d := by
        calc d * ((1 / m) * (1 / m)) * (m * m) = d * ((m * m) * ((1 / m) * (1 / m))) := by ring1
        _ = d * 1 := by rw [hCancel]
        _ = d := by ring1
      rw [hE]
    · apply (div_le_iff_pos (mul_pos_direct hm hm)).mpr
      have hE : d = d * ((1 / m) * (1 / m)) * (m * m) := by
        calc d = d * 1 := by ring1
        _ = d * ((m * m) * ((1 / m) * (1 / m))) := by rw [hCancel]
        _ = d * ((1 / m) * (1 / m)) * (m * m) := by ring1
      rw [← hE]
  rw [hId, normSq_mul]
  calc normSq (c1 - c2) * normSq (c1⁻¹ * c2⁻¹)
      ≤ d * ((1 / m) * (1 / m)) :=
        mul_le_mul_direct hDiff hInvProd (normSq_nonneg _) ((normSq_nonneg _).trans hDiff)
  _ = d / (m * m) := hEqDiv

private theorem ofGaussian_mul_inv_cancel {c : Canonical} (hc : c ≠ 0) (z : BallValue) :
    ApproxEq (mul (ofGaussian c) (mul z (ofGaussian (c⁻¹)))) z := by
  have s1 : ApproxEq (mul (ofGaussian c) (mul z (ofGaussian (c⁻¹))))
      (mul (mul (ofGaussian c) (ofGaussian (c⁻¹))) z) :=
    approxEq_trans (BallValue.mul_congr (approxEq_refl _) (BallValue.mul_comm z _))
      (approxEq_symm (BallValue.mul_assoc _ _ _))
  have s2 : ApproxEq (mul (ofGaussian c) (ofGaussian (c⁻¹))) one := by
    have hM := BallValue.ofGaussian_mul c (c⁻¹)
    rw [Canonical.mul_inv_cancel c hc] at hM
    exact approxEq_symm hM
  exact approxEq_trans s1 (approxEq_trans (BallValue.mul_congr s2 (approxEq_refl z)) (BallValue.one_mul z))

private theorem isZero_evalGenericMonic_of_res_zero {n h r : Nat}
    (T : IntegralTower n h r) (outNum : AlgElem n r) (outDen : BasePoly n)
    (a : Fin n → Canonical) (v : Fin h → BallValue) (hVal : ValidIntegral ringEval T a v)
    (hDenNe : outDen.eval a ≠ 0)
    (hResZero : IsZero (evalAlg ringEval T a v (monicResidualElem T outNum outDen))) :
    IsZero (evalGenericMonic ringEval a (mul (evalAlg ringEval T a v outNum) (ofGaussian ((outDen.eval a)⁻¹)))) := by
  let z := mul (evalAlg ringEval T a v outNum) (ofGaussian ((outDen.eval a)⁻¹))
  have hNum : ApproxEq (mul (ofGaussian (outDen.eval a)) z) (evalAlg ringEval T a v outNum) :=
    ofGaussian_mul_inv_cancel hDenNe _
  have hResEq := evalAlg_monicResidualElem ringEval T a v hVal outNum outDen z hNum
  have hProdZ : IsZero (mul (pow (ofGaussian (outDen.eval a)) n) (evalGenericMonic ringEval a z)) :=
    approxEq_trans (approxEq_symm hResEq) hResZero
  have hDenPowNe : ¬ IsZero (pow (ofGaussian (outDen.eval a)) n) := fun hPZ => by
    have hZ : IsZero (ofGaussian (outDen.eval a)) := ringEval.isZero_of_pow_zero hPZ
    exact BallValue.ofGaussian_ne_zero hDenNe hZ
  exact zero_of_mul_zero_of_ne_zero hDenPowNe hProdZ

/-! ## Lifting a family of Vieta loops into `CoeffLoop`s and proving `OptionRelated` -/

/-- Rational-quotient output value `evalAlg outNum / outDen.eval a` at a tower state `v`. -/
@[expose] def branchOutput {n h r : Nat} (T : IntegralTower n h r) (outNum : AlgElem n r)
    (outDen : BasePoly n) (a : Fin n → Canonical) (v : Fin h → BallValue) : BallValue :=
  mul (evalAlg ringEval T a v outNum) (ofGaussian ((outDen.eval a)⁻¹))

/-- Loop exceptional polynomial `(integralTowerGapPoly T * outDen) * resDecomp.coeff` for a regular
`IntegralTower` output quotient `outNum / outDen`. -/
@[expose] def towerLoopExceptionalPoly {n h r : Nat} (T : IntegralTower n h r)
    (outNum : AlgElem n r) (outDen : BasePoly n) : BasePoly n :=
  (integralTowerGapPoly T * outDen) *
    (lowestTermDecomp (charPoly (mulMat T (monicResidualElem T outNum outDen)))
      (charPoly_terms_ne_nil _ basePoly_one_ne_zero)).coeff

private theorem isZero_res_of_branchOutput_root {n h r : Nat}
    (T : IntegralTower n h r) (outNum : AlgElem n r) (outDen : BasePoly n)
    (p : Fin n → Canonical) (hDenNe : outDen.eval (vietaCoeffs p) ≠ 0)
    (v : Fin h → BallValue) (hVal : ValidIntegral ringEval T (vietaCoeffs p) v)
    (k : Fin n) (hk : ApproxEq (branchOutput T outNum outDen (vietaCoeffs p) v) (ofGaussian (p k))) :
    IsZero (evalAlg ringEval T (vietaCoeffs p) v (monicResidualElem T outNum outDen)) :=
  approxEq_trans
    (evalAlg_monicResidualElem ringEval T (vietaCoeffs p) v hVal outNum outDen
      (branchOutput T outNum outDen (vietaCoeffs p) v)
      (ofGaussian_mul_inv_cancel hDenNe _))
    (approxEq_trans
      (BallValue.mul_congr (approxEq_refl _) (isZero_evalGenericMonic_of_approxEq_vietaRoot p k hk))
      (ringEval.mul_zero _))

private theorem evalAlg_congr_a {n j r : Nat} (T : IntegralTower n j r) (v : Fin j → BallValue)
    (w : AlgElem n r) {a1 a2 : Fin n → Canonical} (hEq : ∀ k, a1 k = a2 k) :
    ApproxEq (evalAlg ringEval T a1 v w) (evalAlg ringEval T a2 v w) :=
  ringEval.sumFin_congr fun i => by
    rw [(w i).eval_congr a1 a2 hEq]
    exact approxEq_refl _

private theorem validIntegral_congr_a {n : Nat} : {j r : Nat} → (T : IntegralTower n j r) →
    {a1 a2 : Fin n → Canonical} → {v : Fin j → BallValue} →
    ValidIntegral ringEval T a1 v → (∀ k, a1 k = a2 k) → ValidIntegral ringEval T a2 v
  | 0, 1, .nil, _, _, _, _, _ => True.intro
  | _ + 1, _, .snoc base _ _ rel, _, _, _, hVal, hEq => by
      obtain ⟨hBase, hPow⟩ := hVal
      exact ⟨validIntegral_congr_a base hBase hEq,
        approxEq_trans hPow (evalAlg_congr_a base _ rel hEq)⟩

/-- Scalar rational arithmetic helper for `resGap` preservation across a step. -/
private theorem res_step_lt_gap {resGap lipA lipV coeffStep dvOut : Rational}
    (hGap : 0 < resGap) (hLA : 1 ≤ lipA) (hLV : 1 ≤ lipV)
    (hC : coeffStep ≤ resGap / (4 * lipA)) (hD : dvOut ≤ resGap / (4 * lipV)) :
    lipA * coeffStep + lipV * dvOut ≤ resGap / 2 := by
  have hLAPos := rat_pos_of_one_le hLA
  have hLVPos := rat_pos_of_one_le hLV
  have h1 : lipA * coeffStep ≤ resGap / 4 := by
    have hM := mul_le_mul_of_nonneg_left_direct hC hLAPos.le
    have hEq : lipA * (resGap / (4 * lipA)) = resGap / 4 := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      have hInv : (4 * lipA) * (4 * lipA)⁻¹ = 1 := mul_inv_cancel _ (mul_pos_direct (by decide +kernel) hLAPos).ne'
      have h4 : (4 : Rational) * (4 : Rational)⁻¹ = 1 := by decide +kernel
      calc lipA * (resGap * (4 * lipA)⁻¹)
          = (resGap * (4 : Rational)⁻¹) * ((4 * lipA) * (4 * lipA)⁻¹) := by
              have h4L : (4 * (4 : Rational)⁻¹) * lipA = lipA := by rw [h4]; ring1
              calc lipA * (resGap * (4 * lipA)⁻¹)
                  = ((4 * (4 : Rational)⁻¹) * lipA) * (resGap * (4 * lipA)⁻¹) := by rw [h4L]
              _ = (resGap * (4 : Rational)⁻¹) * ((4 * lipA) * (4 * lipA)⁻¹) := by ring1
      _ = resGap * (4 : Rational)⁻¹ * 1 := by rw [hInv]
      _ = resGap * (4 : Rational)⁻¹ := by ring1
    rwa [hEq] at hM
  have h2 : lipV * dvOut ≤ resGap / 4 := by
    have hM := mul_le_mul_of_nonneg_left_direct hD hLVPos.le
    have hEq : lipV * (resGap / (4 * lipV)) = resGap / 4 := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      have hInv : (4 * lipV) * (4 * lipV)⁻¹ = 1 := mul_inv_cancel _ (mul_pos_direct (by decide +kernel) hLVPos).ne'
      have h4 : (4 : Rational) * (4 : Rational)⁻¹ = 1 := by decide +kernel
      calc lipV * (resGap * (4 * lipV)⁻¹)
          = (resGap * (4 : Rational)⁻¹) * ((4 * lipV) * (4 * lipV)⁻¹) := by
              have h4L : (4 * (4 : Rational)⁻¹) * lipV = lipV := by rw [h4]; ring1
              calc lipV * (resGap * (4 * lipV)⁻¹)
                  = ((4 * (4 : Rational)⁻¹) * lipV) * (resGap * (4 * lipV)⁻¹) := by rw [h4L]
              _ = (resGap * (4 : Rational)⁻¹) * ((4 * lipV) * (4 * lipV)⁻¹) := by ring1
      _ = resGap * (4 : Rational)⁻¹ * 1 := by rw [hInv]
      _ = resGap * (4 : Rational)⁻¹ := by ring1
    rwa [hEq] at hM
  have hHalf : resGap / 4 + resGap / 4 = resGap / 2 := by
    rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
    have hC' : (4 : Rational)⁻¹ + (4 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide +kernel
    calc resGap * (4 : Rational)⁻¹ + resGap * (4 : Rational)⁻¹
        = resGap * ((4 : Rational)⁻¹ + (4 : Rational)⁻¹) := by ring1
    _ = resGap * (2 : Rational)⁻¹ := by rw [hC']
  have _ := hGap
  calc lipA * coeffStep + lipV * dvOut ≤ resGap / 4 + resGap / 4 := add_le_add_direct h1 h2
  _ = resGap / 2 := hHalf

/-- Scalar rational arithmetic helper for `branchOutput` step bound `≤ sepMin / 16`. -/
private theorem out_step_le_sep16 {sepMin outDenMin lipA lipV numB denLip coeffStep dvOut : Rational}
    (hSep : 0 < sepMin) (hDen : 0 < outDenMin) (hLA : 1 ≤ lipA) (hLV : 1 ≤ lipV)
    (hNumB : 1 ≤ numB) (hDenLip : 0 ≤ denLip) (hCS : 0 ≤ coeffStep)
    (hC1 : coeffStep ≤ (sepMin * outDenMin) / (128 * lipA))
    (hD : dvOut ≤ (sepMin * outDenMin) / (128 * lipV))
    (hC2 : coeffStep ≤ (sepMin * (outDenMin * outDenMin)) / (64 * numB * (denLip + 1))) :
    2 * ((lipA * coeffStep + lipV * dvOut) * (1 / outDenMin) +
      numB * ((denLip * coeffStep) / (outDenMin * outDenMin))) ≤ sepMin / 16 := by
  have hLAPos := rat_pos_of_one_le hLA
  have hLVPos := rat_pos_of_one_le hLV
  have hNumPos := rat_pos_of_one_le hNumB
  have hDL1Pos : 0 < denLip + 1 := lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (by
    calc (1 : Rational) = 0 + 1 := by ring1
    _ ≤ denLip + 1 := add_le_add_direct hDenLip (le_refl _))
  have hDenSqPos : 0 < outDenMin * outDenMin := mul_pos_direct hDen hDen
  have hT1A : lipA * coeffStep ≤ (sepMin * outDenMin) / 128 := by
    have hM := mul_le_mul_of_nonneg_left_direct hC1 hLAPos.le
    have hEq : lipA * ((sepMin * outDenMin) / (128 * lipA)) = (sepMin * outDenMin) / 128 := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      have hInv := mul_inv_cancel (128 * lipA) (mul_pos_direct (by decide +kernel) hLAPos).ne'
      have h128 : (128 : Rational) * (128 : Rational)⁻¹ = 1 := by decide +kernel
      calc lipA * ((sepMin * outDenMin) * (128 * lipA)⁻¹)
          = ((sepMin * outDenMin) * (128 : Rational)⁻¹) * ((128 * lipA) * (128 * lipA)⁻¹) := by
              have hL : (128 * (128 : Rational)⁻¹) * lipA = lipA := by rw [h128]; ring1
              calc lipA * ((sepMin * outDenMin) * (128 * lipA)⁻¹)
                  = ((128 * (128 : Rational)⁻¹) * lipA) * ((sepMin * outDenMin) * (128 * lipA)⁻¹) := by rw [hL]
              _ = ((sepMin * outDenMin) * (128 : Rational)⁻¹) * ((128 * lipA) * (128 * lipA)⁻¹) := by ring1
      _ = (sepMin * outDenMin) * (128 : Rational)⁻¹ * 1 := by rw [hInv]
      _ = (sepMin * outDenMin) * (128 : Rational)⁻¹ := by ring1
    rwa [hEq] at hM
  have hT1V : lipV * dvOut ≤ (sepMin * outDenMin) / 128 := by
    have hM := mul_le_mul_of_nonneg_left_direct hD hLVPos.le
    have hEq : lipV * ((sepMin * outDenMin) / (128 * lipV)) = (sepMin * outDenMin) / 128 := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      have hInv := mul_inv_cancel (128 * lipV) (mul_pos_direct (by decide +kernel) hLVPos).ne'
      have h128 : (128 : Rational) * (128 : Rational)⁻¹ = 1 := by decide +kernel
      calc lipV * ((sepMin * outDenMin) * (128 * lipV)⁻¹)
          = ((sepMin * outDenMin) * (128 : Rational)⁻¹) * ((128 * lipV) * (128 * lipV)⁻¹) := by
              have hL : (128 * (128 : Rational)⁻¹) * lipV = lipV := by rw [h128]; ring1
              calc lipV * ((sepMin * outDenMin) * (128 * lipV)⁻¹)
                  = ((128 * (128 : Rational)⁻¹) * lipV) * ((sepMin * outDenMin) * (128 * lipV)⁻¹) := by rw [hL]
              _ = ((sepMin * outDenMin) * (128 : Rational)⁻¹) * ((128 * lipV) * (128 * lipV)⁻¹) := by ring1
      _ = (sepMin * outDenMin) * (128 : Rational)⁻¹ * 1 := by rw [hInv]
      _ = (sepMin * outDenMin) * (128 : Rational)⁻¹ := by ring1
    rwa [hEq] at hM
  have hT1 : (lipA * coeffStep + lipV * dvOut) * (1 / outDenMin) ≤ sepMin / 64 := by
    have hSum : lipA * coeffStep + lipV * dvOut ≤ (sepMin * outDenMin) / 64 := by
      have hC : (128 : Rational)⁻¹ + (128 : Rational)⁻¹ = (64 : Rational)⁻¹ := by decide +kernel
      have hEq : (sepMin * outDenMin) / 128 + (sepMin * outDenMin) / 128 = (sepMin * outDenMin) / 64 := by
        rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
        calc (sepMin * outDenMin) * (128 : Rational)⁻¹ + (sepMin * outDenMin) * (128 : Rational)⁻¹
            = (sepMin * outDenMin) * ((128 : Rational)⁻¹ + (128 : Rational)⁻¹) := by ring1
        _ = (sepMin * outDenMin) * (64 : Rational)⁻¹ := by rw [hC]
      rw [← hEq]; exact add_le_add_direct hT1A hT1V
    have hInvPos : 0 < 1 / outDenMin := div_pos_direct (by decide +kernel) hDen
    have hMul := mul_le_mul_of_nonneg_right_direct hSum hInvPos.le
    have hCancel : ((sepMin * outDenMin) / 64) * (1 / outDenMin) = sepMin / 64 := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      have hM := mul_inv_cancel outDenMin hDen.ne'
      calc (sepMin * outDenMin * (64 : Rational)⁻¹) * (1 * outDenMin⁻¹)
          = (sepMin * (64 : Rational)⁻¹) * (outDenMin * outDenMin⁻¹) := by ring1
      _ = (sepMin * (64 : Rational)⁻¹) * 1 := by rw [hM]
      _ = sepMin * (64 : Rational)⁻¹ := by ring1
    rwa [hCancel] at hMul
  have hT2 : numB * ((denLip * coeffStep) / (outDenMin * outDenMin)) ≤ sepMin / 64 := by
    have hDL : denLip ≤ denLip + 1 := by
      calc denLip = denLip + 0 := by ring1
      _ ≤ denLip + 1 := add_le_add_direct (le_refl _) (by decide +kernel)
    have hM1 : (numB * (denLip + 1)) * coeffStep ≤ (sepMin * (outDenMin * outDenMin)) / 64 := by
      have hM := mul_le_mul_of_nonneg_left_direct hC2 (mul_pos_direct hNumPos hDL1Pos).le
      have hEq : (numB * (denLip + 1)) * ((sepMin * (outDenMin * outDenMin)) / (64 * numB * (denLip + 1))) =
          (sepMin * (outDenMin * outDenMin)) / 64 := by
        rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
        have hDenAllPos : 0 < 64 * numB * (denLip + 1) :=
          mul_pos_direct (mul_pos_direct (by decide +kernel) hNumPos) hDL1Pos
        have hInv := mul_inv_cancel _ hDenAllPos.ne'
        have h64 : (64 : Rational) * (64 : Rational)⁻¹ = 1 := by decide +kernel
        have hL : (64 * (64 : Rational)⁻¹) * (numB * (denLip + 1)) = numB * (denLip + 1) := by rw [h64]; ring1
        calc (numB * (denLip + 1)) * ((sepMin * (outDenMin * outDenMin)) * (64 * numB * (denLip + 1))⁻¹)
            = ((64 * (64 : Rational)⁻¹) * (numB * (denLip + 1))) *
                ((sepMin * (outDenMin * outDenMin)) * (64 * numB * (denLip + 1))⁻¹) := by rw [hL]
        _ = ((sepMin * (outDenMin * outDenMin)) * (64 : Rational)⁻¹) *
              ((64 * numB * (denLip + 1)) * (64 * numB * (denLip + 1))⁻¹) := by ring1
        _ = (sepMin * (outDenMin * outDenMin)) * (64 : Rational)⁻¹ * 1 := by rw [hInv]
        _ = (sepMin * (outDenMin * outDenMin)) * (64 : Rational)⁻¹ := by ring1
      rwa [hEq] at hM
    have hM0 : numB * (denLip * coeffStep) ≤ (sepMin * (outDenMin * outDenMin)) / 64 := by
      calc numB * (denLip * coeffStep)
          = (numB * denLip) * coeffStep := by ring1
      _ ≤ (numB * (denLip + 1)) * coeffStep :=
            mul_le_mul_of_nonneg_right_direct (mul_le_mul_of_nonneg_left_direct hDL hNumPos.le) hCS
      _ ≤ (sepMin * (outDenMin * outDenMin)) / 64 := hM1
    have hInvSqPos : 0 < (outDenMin * outDenMin)⁻¹ := inv_pos_direct hDenSqPos
    have hRearr : numB * ((denLip * coeffStep) / (outDenMin * outDenMin)) =
        (numB * (denLip * coeffStep)) * (outDenMin * outDenMin)⁻¹ := by
      rw [div_eq_mul_inv_direct]; ring1
    have hCancel : ((sepMin * (outDenMin * outDenMin)) / 64) * (outDenMin * outDenMin)⁻¹ = sepMin / 64 := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      have hInv := mul_inv_cancel (outDenMin * outDenMin) hDenSqPos.ne'
      calc (sepMin * (outDenMin * outDenMin) * (64 : Rational)⁻¹) * (outDenMin * outDenMin)⁻¹
          = (sepMin * (64 : Rational)⁻¹) * ((outDenMin * outDenMin) * (outDenMin * outDenMin)⁻¹) := by ring1
      _ = (sepMin * (64 : Rational)⁻¹) * 1 := by rw [hInv]
      _ = sepMin * (64 : Rational)⁻¹ := by ring1
    rw [hRearr, ← hCancel]
    exact mul_le_mul_of_nonneg_right_direct hM0 hInvSqPos.le
  have h16 : 2 * (sepMin / 64 + sepMin / 64) = sepMin / 16 := by
    rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
    have hC : (2 : Rational) * ((64 : Rational)⁻¹ + (64 : Rational)⁻¹) = (16 : Rational)⁻¹ := by decide +kernel
    calc 2 * (sepMin * (64 : Rational)⁻¹ + sepMin * (64 : Rational)⁻¹)
        = (2 * ((64 : Rational)⁻¹ + (64 : Rational)⁻¹)) * sepMin := by ring1
    _ = (16 : Rational)⁻¹ * sepMin := by rw [hC]
    _ = sepMin * (16 : Rational)⁻¹ := by ring1
  have _ := hSep
  calc 2 * ((lipA * coeffStep + lipV * dvOut) * (1 / outDenMin) +
        numB * ((denLip * coeffStep) / (outDenMin * outDenMin)))
      ≤ 2 * (sepMin / 64 + sepMin / 64) :=
        mul_le_mul_of_nonneg_left_direct (add_le_add_direct hT1 hT2) (by decide +kernel)
  _ = sepMin / 16 := h16

set_option genInjectivity false in
/-- Positive rational scale thresholds for root tracking along a subdivided Vieta loop. -/
private structure TrackingScales where
  /-- Uniform coefficient norm-squared bound (`≥ 1`). -/
  aBound : Rational
  /-- Tower exceptional-polynomial lower bound. -/
  towerExcMin : Rational
  /-- Output denominator lower bound. -/
  outDenMin : Rational
  /-- Residual characteristic-polynomial lowest-coefficient lower bound. -/
  resCMin : Rational
  /-- Minimum root separation squared. -/
  sepMin : Rational
  /-- Per-step vertical tower movement budget. -/
  dvOut : Rational
  /-- Per-step coefficient movement budget. -/
  coeffStep : Rational

set_option genInjectivity false in
/-- Positivity and unit-floor witnesses for a `TrackingScales` configuration. -/
private structure TrackingScalesPos (sc : TrackingScales) : Prop where
  /-- `1 ≤ sc.aBound`. -/
  aBound : 1 ≤ sc.aBound
  /-- `0 < sc.towerExcMin`. -/
  towerExcMin : 0 < sc.towerExcMin
  /-- `0 < sc.outDenMin`. -/
  outDenMin : 0 < sc.outDenMin
  /-- `0 < sc.resCMin`. -/
  resCMin : 0 < sc.resCMin
  /-- `0 < sc.sepMin`. -/
  sepMin : 0 < sc.sepMin
  /-- `0 < sc.dvOut`. -/
  dvOut : 0 < sc.dvOut
  /-- `0 < sc.coeffStep`. -/
  coeffStep : 0 < sc.coeffStep

set_option genInjectivity false in
/-- Step-size and Lipschitz-margin bounds ensuring one tower step tracks both residual zero status
and the selected root index. -/
private structure TrackingStepBounds {n h r : Nat} (T : IntegralTower n h r)
    (outNum : AlgElem n r) (outDen : BasePoly n) (sc : TrackingScales) : Prop where
  /-- Coefficient step fits the tower continuation requirement. -/
  stepReq : sc.coeffStep ≤ stepReq T sc.aBound sc.towerExcMin sc.dvOut
  /-- Vertical move fits the residual gap margin. -/
  dvRes : sc.dvOut ≤ elemGap T (monicResidualElem T outNum outDen) sc.aBound sc.resCMin /
    (4 * algElemLipV T (monicResidualElem T outNum outDen) sc.aBound)
  /-- Coefficient move fits the residual gap margin. -/
  csRes : sc.coeffStep ≤ elemGap T (monicResidualElem T outNum outDen) sc.aBound sc.resCMin /
    (4 * algElemLipA T (monicResidualElem T outNum outDen) sc.aBound)
  /-- Vertical move fits the output-branch separation margin. -/
  dvOut : sc.dvOut ≤ (sc.sepMin * sc.outDenMin) / (128 * algElemLipV T outNum sc.aBound)
  /-- Coefficient move fits the numerator output-branch separation margin. -/
  csOut1 : sc.coeffStep ≤ (sc.sepMin * sc.outDenMin) / (128 * algElemLipA T outNum sc.aBound)
  /-- Coefficient move fits the denominator output-branch separation margin. -/
  csOut2 : sc.coeffStep ≤ (sc.sepMin * (sc.outDenMin * sc.outDenMin)) /
    (64 * algElemBound T outNum sc.aBound * (lipschitzSqBound outDen sc.aBound + 1))

/-- Single-step invariance of residual vanishing and continuous root tracking along one sub-step
`w1 → w2` of a subdivided Vieta loop. -/
private theorem step_tracks_root {n h r : Nat} (T : IntegralTower n h r) (hDeg : AllDegGeTwo T)
    (outNum : AlgElem n r) (outDen : BasePoly n)
    {sc : TrackingScales} (hPos : TrackingScalesPos sc)
    (hBounds : TrackingStepBounds T outNum outDen sc)
    {r1 r2 : Fin n → Canonical}
    (ha1 : ∀ j, normSq (vietaCoeffs r1 j) ≤ sc.aBound)
    (ha2 : ∀ j, normSq (vietaCoeffs r2 j) ≤ sc.aBound)
    (hTGap1 : sc.towerExcMin ≤ normSq ((integralTowerGapPoly T).eval (vietaCoeffs r1)))
    (hTGap2 : sc.towerExcMin ≤ normSq ((integralTowerGapPoly T).eval (vietaCoeffs r2)))
    (hDen1 : sc.outDenMin ≤ normSq (outDen.eval (vietaCoeffs r1)))
    (hDen2 : sc.outDenMin ≤ normSq (outDen.eval (vietaCoeffs r2)))
    (hRC1 : sc.resCMin ≤ normSq ((lowestTermDecomp (charPoly (mulMat T (monicResidualElem T outNum outDen)))
      (charPoly_terms_ne_nil _ basePoly_one_ne_zero)).coeff.eval (vietaCoeffs r1)))
    (hRC2 : sc.resCMin ≤ normSq ((lowestTermDecomp (charPoly (mulMat T (monicResidualElem T outNum outDen)))
      (charPoly_terms_ne_nil _ basePoly_one_ne_zero)).coeff.eval (vietaCoeffs r2)))
    (hSep2 : ∀ i j : Fin n, i ≠ j → sc.sepMin ≤ normSq (r2 i - r2 j))
    (hAStep : ∀ j, normSq (vietaCoeffs r2 j - vietaCoeffs r1 j) ≤ sc.coeffStep)
    (hRStep : ∀ k, normSq (r2 k - r1 k) ≤ sc.sepMin / 16)
    (v1 : Fin h → BallValue) (hVal1 : ValidIntegral ringEval T (vietaCoeffs r1) v1) :
    let resElem := monicResidualElem T outNum outDen
    let s := stepTower T hDeg hPos.aBound hPos.towerExcMin hPos.dvOut (vietaCoeffs r1) (vietaCoeffs r2)
      ha1 ha2 hTGap1 hTGap2 (fun j => (hAStep j).trans hBounds.stepReq) v1 hVal1
    (IsZero (evalAlg ringEval T (vietaCoeffs r1) v1 resElem) ↔
      IsZero (evalAlg ringEval T (vietaCoeffs r2) s.val resElem)) ∧
    (IsZero (evalAlg ringEval T (vietaCoeffs r1) v1 resElem) →
      ∀ k : Fin n, ApproxEq (branchOutput T outNum outDen (vietaCoeffs r1) v1) (ofGaussian (r1 k)) →
        ApproxEq (branchOutput T outNum outDen (vietaCoeffs r2) s.val) (ofGaussian (r2 k))) := by
  rcases sc with ⟨aBound, towerExcMin, outDenMin, resCMin, sepMin, dvOut, coeffStep⟩
  rcases hPos with ⟨hAB, hTExc, hDenMin, hResCMin, hSep, hDv, hCS⟩
  intro resElem s
  let a1 := vietaCoeffs r1
  let a2 := vietaCoeffs r2
  have hResGapPos := elemGap_pos T resElem aBound hResCMin
  have hMoveDv : ∀ i, NormSqLe (sub (s.val i) (v1 i)) dvOut := fun i =>
    BallValue.NormSqLe.mono (s.property.2 i) (Basic.min_le_left _ _)
  have hResDiff := evalAlg_sub_normSqLe T resElem hAB hCS.le hDv.le a1 a2 ha1 ha2 hAStep v1 s.val
    hVal1 s.property.1 hMoveDv
  have hResDiffHalf : NormSqLe (sub (evalAlg ringEval T a2 s.val resElem) (evalAlg ringEval T a1 v1 resElem))
      (elemGap T resElem aBound resCMin / 2) :=
    BallValue.NormSqLe.mono hResDiff
      (res_step_lt_gap hResGapPos (one_le_algElemLipA T resElem aBound) (one_le_algElemLipV T resElem aBound)
        hBounds.csRes hBounds.dvRes)
  have hHalfLtGap : elemGap T resElem aBound resCMin / 2 < elemGap T resElem aBound resCMin := by
    rw [div_eq_mul_inv_direct]
    calc elemGap T resElem aBound resCMin * (2 : Rational)⁻¹
        = (2 : Rational)⁻¹ * elemGap T resElem aBound resCMin := by ring1
    _ < 1 * elemGap T resElem aBound resCMin := mul_lt_mul_of_pos_right_direct (by decide +kernel) hResGapPos
    _ = elemGap T resElem aBound resCMin := by ring1
  have hResIff : IsZero (evalAlg ringEval T a1 v1 resElem) ↔ IsZero (evalAlg ringEval T a2 s.val resElem) := by
    constructor
    · intro hZ1
      apply isZero_of_not_not; intro hNz2
      have hGe2 := algElem_dichotomy T resElem hAB hResCMin a2 ha2 hRC2 s.val s.property.1 hNz2
      have hLe2 : NormSqLe (evalAlg ringEval T a2 s.val resElem) (elemGap T resElem aBound resCMin / 2) :=
        BallValue.NormSqLe.congr
          (approxEq_trans (BallValue.sub_congr (approxEq_refl _) hZ1) (BallValue.sub_zero _)) hResDiffHalf
      exact false_of_normSqLe_and_normSqGe hHalfLtGap hLe2 hGe2
    · intro hZ2
      apply isZero_of_not_not; intro hNz1
      have hGe1 := algElem_dichotomy T resElem hAB hResCMin a1 ha1 hRC1 v1 hVal1 hNz1
      have hLe1 : NormSqLe (evalAlg ringEval T a1 v1 resElem) (elemGap T resElem aBound resCMin / 2) :=
        BallValue.NormSqLe.congr
          (approxEq_trans (BallValue.neg_sub _ _)
            (approxEq_trans (BallValue.sub_congr (approxEq_refl _) hZ2) (BallValue.sub_zero _)))
          (BallValue.NormSqLe.neg hResDiffHalf)
      exact false_of_normSqLe_and_normSqGe hHalfLtGap hLe1 hGe1
  refine ⟨hResIff, fun hZ1 k hk1 => ?_⟩
  have hZ2 : IsZero (evalAlg ringEval T a2 s.val resElem) := hResIff.mp hZ1
  have hDen2Ne : outDen.eval a2 ≠ 0 := fun hZ => by
    rw [hZ, normSq_zero] at hDen2
    exact lt_irrefl _ (lt_of_lt_of_le hDenMin hDen2)
  have hMonicZ2 := isZero_evalGenericMonic_of_res_zero T outNum outDen a2 s.val s.property.1 hDen2Ne hZ2
  obtain ⟨k', hk2⟩ := findMatchingVietaRoot r2 hSep hSep2 (branchOutput T outNum outDen a2 s.val) hMonicZ2
  have hOutDiff : NormSqLe (sub (branchOutput T outNum outDen a2 s.val) (branchOutput T outNum outDen a1 v1))
      (sepMin / 16) := by
    have hNumDiff := evalAlg_sub_normSqLe T outNum hAB hCS.le hDv.le a1 a2 ha1 ha2 hAStep v1 s.val
      hVal1 s.property.1 hMoveDv
    have hNum1B := evalAlg_normSqLe T outNum hAB a1 ha1 v1 hVal1
    have hInv2B : NormSqLe (ofGaussian ((outDen.eval a2)⁻¹)) (1 / outDenMin) :=
      BallValue.NormSqLe.mono (normSqLe_ofGaussian _) (normSq_inv_le hDenMin hDen2)
    have hDenDiff : normSq (outDen.eval a1 - outDen.eval a2) ≤ lipschitzSqBound outDen aBound * coeffStep :=
      normSq_eval_sub_le outDen (rat_nonneg_of_one_le hAB) hCS.le a1 a2 ha1 ha2
        (fun j => by rw [normSq_sub_comm]; exact hAStep j)
    have hInvDiff : NormSqLe (sub (ofGaussian ((outDen.eval a2)⁻¹)) (ofGaussian ((outDen.eval a1)⁻¹)))
        ((lipschitzSqBound outDen aBound * coeffStep) / (outDenMin * outDenMin)) :=
      BallValue.NormSqLe.mono (normSqLe_ofGaussian_sub _ _)
        (normSq_inv_sub_inv_le hDenMin hDen1 hDen2 hDenDiff)
    have hLipNN : 0 ≤ algElemLipA T outNum aBound * coeffStep + algElemLipV T outNum aBound * dvOut :=
      add_nonneg
        (mul_nonneg_direct (rat_nonneg_of_one_le (one_le_algElemLipA T outNum aBound)) hCS.le)
        (mul_nonneg_direct (rat_nonneg_of_one_le (one_le_algElemLipV T outNum aBound)) hDv.le)
    have hT1 := BallValue.NormSqLe.mul hLipNN (div_pos_direct (by decide +kernel) hDenMin).le hNumDiff hInv2B
    have hT2 := BallValue.NormSqLe.mul (rat_nonneg_of_one_le (one_le_algElemBound T outNum aBound))
      (div_nonneg_direct (mul_nonneg_direct (lipschitzSqBound_nonneg outDen (rat_nonneg_of_one_le hAB)) hCS.le)
        (mul_pos_direct hDenMin hDenMin).le) hNum1B hInvDiff
    have hSum := BallValue.NormSqLe.congr (mul_sub_mul _ _ _ _) (BallValue.NormSqLe.add hT1 hT2)
    exact BallValue.NormSqLe.mono hSum
      (out_step_le_sep16 hSep hDenMin (one_le_algElemLipA T outNum aBound) (one_le_algElemLipV T outNum aBound)
        (one_le_algElemBound T outNum aBound) (lipschitzSqBound_nonneg outDen (rat_nonneg_of_one_le hAB))
        hCS.le hBounds.csOut1 hBounds.dvOut hBounds.csOut2)
  have hClose : normSq (r2 k' - r2 k) ≤ sepMin / 4 := by
    have hSubEq : ApproxEq (add (sub (branchOutput T outNum outDen a2 s.val) (branchOutput T outNum outDen a1 v1))
        (sub (ofGaussian (r1 k)) (ofGaussian (r2 k)))) (ofGaussian (r2 k' - r2 k)) := by
      have h1 : ApproxEq (sub (branchOutput T outNum outDen a2 s.val) (branchOutput T outNum outDen a1 v1))
          (sub (ofGaussian (r2 k')) (ofGaussian (r1 k))) := BallValue.sub_congr hk2 hk1
      have hTele : ApproxEq (add (sub (ofGaussian (r2 k')) (ofGaussian (r1 k)))
          (sub (ofGaussian (r1 k)) (ofGaussian (r2 k)))) (sub (ofGaussian (r2 k')) (ofGaussian (r2 k))) := by
        have t1 := BallValue.add_assoc (ofGaussian (r2 k')) (neg (ofGaussian (r1 k)))
          (add (ofGaussian (r1 k)) (neg (ofGaussian (r2 k))))
        have t2 : ApproxEq (add (neg (ofGaussian (r1 k))) (add (ofGaussian (r1 k)) (neg (ofGaussian (r2 k)))))
            (neg (ofGaussian (r2 k))) :=
          approxEq_trans (approxEq_symm (BallValue.add_assoc _ _ _))
            (approxEq_trans (BallValue.add_congr (BallValue.neg_add_cancel _) (approxEq_refl _)) (BallValue.zero_add _))
        exact approxEq_trans t1 (BallValue.add_congr (approxEq_refl _) t2)
      have hG : ApproxEq (sub (ofGaussian (r2 k')) (ofGaussian (r2 k))) (ofGaussian (r2 k' - r2 k)) := by
        rw [Purelib.Data.Gaussian.Basic.sub_eq_add_neg]
        exact approxEq_symm (approxEq_trans (BallValue.ofGaussian_add (r2 k') (-(r2 k)))
          (BallValue.add_congr (approxEq_refl _) (BallValue.ofGaussian_neg (r2 k))))
      exact approxEq_trans (BallValue.add_congr h1 (approxEq_refl _)) (approxEq_trans hTele hG)
    have hRStepBall : NormSqLe (sub (ofGaussian (r1 k)) (ofGaussian (r2 k))) (sepMin / 16) :=
      BallValue.NormSqLe.mono (normSqLe_ofGaussian_sub (r1 k) (r2 k))
        (by rw [normSq_sub_comm]; exact hRStep k)
    have h216 : 2 * (sepMin / 16 + sepMin / 16) = sepMin / 4 := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      have hC : (2 : Rational) * ((16 : Rational)⁻¹ + (16 : Rational)⁻¹) = (4 : Rational)⁻¹ := by decide +kernel
      calc 2 * (sepMin * (16 : Rational)⁻¹ + sepMin * (16 : Rational)⁻¹)
          = (2 * ((16 : Rational)⁻¹ + (16 : Rational)⁻¹)) * sepMin := by ring1
      _ = (4 : Rational)⁻¹ * sepMin := by rw [hC]
      _ = sepMin * (4 : Rational)⁻¹ := by ring1
    have hBallLe : NormSqLe (ofGaussian (r2 k' - r2 k)) (sepMin / 4) := by
      have hAdd := BallValue.NormSqLe.add hOutDiff hRStepBall
      rw [h216] at hAdd
      exact BallValue.NormSqLe.congr hSubEq hAdd
    exact normSq_le_of_normSqLe_ofGaussian hBallLe
  by_cases hEqK : k' = k
  · subst hEqK; exact hk2
  · have hGe := hSep2 k' k hEqK
    have h4Lt : sepMin / 4 < sepMin := by
      rw [div_eq_mul_inv_direct]
      calc sepMin * (4 : Rational)⁻¹ = (4 : Rational)⁻¹ * sepMin := by ring1
      _ < 1 * sepMin := mul_lt_mul_of_pos_right_direct (by decide +kernel) hSep
      _ = sepMin := by ring1
    exact False.elim (lt_irrefl _ (lt_of_le_of_lt (hGe.trans hClose) h4Lt))

/-- Multi-step induction along a `w`-plane vertex chain tracking residual zero status and root index. -/
private theorem chain_tracks_root {n h r : Nat} (T : IntegralTower n h r) (hDeg : AllDegGeTwo T)
    (outNum : AlgElem n r) (outDen : BasePoly n) (p : Fin n → Canonical) (perm : Bijection n n)
    {sc : TrackingScales} (hPos : TrackingScalesPos sc)
    (hBounds : TrackingStepBounds T outNum outDen sc)
    (w1 : Canonical) (rest : List Canonical)
    (hA : ∀ w ∈ w1 :: rest, ∀ j, normSq (vietaCoeffs (rootAt p perm w) j) ≤ sc.aBound)
    (hTG : ∀ w ∈ w1 :: rest, sc.towerExcMin ≤ normSq ((integralTowerGapPoly T).eval (vietaCoeffs (rootAt p perm w))))
    (hDG : ∀ w ∈ w1 :: rest, sc.outDenMin ≤ normSq (outDen.eval (vietaCoeffs (rootAt p perm w))))
    (hRG : ∀ w ∈ w1 :: rest, sc.resCMin ≤ normSq
      ((lowestTermDecomp (charPoly (mulMat T (monicResidualElem T outNum outDen)))
        (charPoly_terms_ne_nil _ basePoly_one_ne_zero)).coeff.eval (vietaCoeffs (rootAt p perm w))))
    (hSepAll : ∀ w ∈ w1 :: rest, ∀ i j : Fin n, i ≠ j → sc.sepMin ≤ normSq (rootAt p perm w i - rootAt p perm w j))
    (hWSteps : AdjacentSteps (fun u1 u2 =>
      (∀ j, normSq (vietaCoeffs (rootAt p perm u2) j - vietaCoeffs (rootAt p perm u1) j) ≤ sc.coeffStep) ∧
      (∀ k, normSq (rootAt p perm u2 k - rootAt p perm u1 k) ≤ sc.sepMin / 16)) (w1 :: rest))
    (hBList : ∀ a ∈ (w1 :: rest).map (fun w => vietaCoeffs (rootAt p perm w)), ∀ j, normSq (a j) ≤ sc.aBound)
    (hGList : ∀ a ∈ (w1 :: rest).map (fun w => vietaCoeffs (rootAt p perm w)),
      sc.towerExcMin ≤ normSq ((integralTowerGapPoly T).eval a))
    (hSList : AdjacentSteps (StepClose sc.coeffStep) ((w1 :: rest).map (fun w => vietaCoeffs (rootAt p perm w))))
    (v1 : Fin h → BallValue) (hVal1 : ValidIntegral ringEval T (vietaCoeffs (rootAt p perm w1)) v1) :
    let resElem := monicResidualElem T outNum outDen
    let wEnd := (w1 :: rest).getLast (by intro he; cases he)
    let tc := transportChain T hDeg hPos.aBound hPos.towerExcMin hPos.dvOut hBounds.stepReq
      (vietaCoeffs (rootAt p perm w1)) (rest.map (fun w => vietaCoeffs (rootAt p perm w)))
      hBList hGList hSList v1 hVal1
    (IsZero (evalAlg ringEval T (vietaCoeffs (rootAt p perm w1)) v1 resElem) ↔
      IsZero (evalAlg ringEval T (vietaCoeffs (rootAt p perm wEnd)) tc.val resElem)) ∧
    (IsZero (evalAlg ringEval T (vietaCoeffs (rootAt p perm w1)) v1 resElem) →
      ∀ k : Fin n, ApproxEq (branchOutput T outNum outDen (vietaCoeffs (rootAt p perm w1)) v1)
          (ofGaussian (rootAt p perm w1 k)) →
        ApproxEq (branchOutput T outNum outDen (vietaCoeffs (rootAt p perm wEnd)) tc.val)
          (ofGaussian (rootAt p perm wEnd k))) := by
  rcases sc with ⟨aBound, towerExcMin, outDenMin, resCMin, sepMin, dvOut, coeffStep⟩
  rcases hPos with ⟨hAB, hTExc, hDenMin, hResCMin, hSep, hDv, hCS⟩
  induction rest generalizing w1 v1 with
  | nil =>
      intro resElem wEnd tc
      have hTcEq : tc.val = v1 :=
        transportChain_nil T hDeg hAB hTExc hDv hBounds.stepReq _ hBList hGList hSList v1 hVal1
      rw [hTcEq]
      exact ⟨Iff.rfl, fun _ _ hk => hk⟩
  | cons w2 tl ih =>
      intro resElem wEnd tc
      obtain ⟨⟨hAS1, hRS1⟩, hWRest⟩ := hWSteps
      obtain ⟨hS1, hSRest⟩ := hSList
      have hStep1 := step_tracks_root T hDeg outNum outDen
        ⟨hAB, hTExc, hDenMin, hResCMin, hSep, hDv, hCS⟩ hBounds
        (hA w1 (.head _)) (hA w2 (.tail _ (.head _)))
        (hTG w1 (.head _)) (hTG w2 (.tail _ (.head _)))
        (hDG w1 (.head _)) (hDG w2 (.tail _ (.head _)))
        (hRG w1 (.head _)) (hRG w2 (.tail _ (.head _)))
        (hSepAll w2 (.tail _ (.head _))) hAS1 hRS1 v1 hVal1
      let s1 := stepTower T hDeg hAB hTExc hDv (vietaCoeffs (rootAt p perm w1)) (vietaCoeffs (rootAt p perm w2))
        (hA w1 (.head _)) (hA w2 (.tail _ (.head _)))
        (hTG w1 (.head _)) (hTG w2 (.tail _ (.head _)))
        (fun j => (hAS1 j).trans hBounds.stepReq) v1 hVal1
      have hTcEq : tc.val = (transportChain T hDeg hAB hTExc hDv hBounds.stepReq
          (vietaCoeffs (rootAt p perm w2)) (tl.map (fun w => vietaCoeffs (rootAt p perm w)))
          (fun a ha => hBList a (.tail _ ha)) (fun a ha => hGList a (.tail _ ha))
          hSRest s1.val s1.property.1).val :=
        transportChain_cons T hDeg hAB hTExc hDv hBounds.stepReq _ _ _ hBList hGList ⟨hS1, hSRest⟩ v1 hVal1
      have hRec := ih w2 s1.val s1.property.1
        (fun w hw => hA w (.tail _ hw)) (fun w hw => hTG w (.tail _ hw))
        (fun w hw => hDG w (.tail _ hw)) (fun w hw => hRG w (.tail _ hw))
        (fun w hw => hSepAll w (.tail _ hw)) hWRest
        (fun a ha => hBList a (.tail _ ha)) (fun a ha => hGList a (.tail _ ha))
        hSRest
      rw [hTcEq]
      refine ⟨hStep1.1.trans hRec.1, fun hZ1 k hk1 => ?_⟩
      exact hRec.2 (hStep1.1.mp hZ1) k (hStep1.2 hZ1 k hk1)

/-- Transporting along two pointwise-equal coefficient chains from `ApproxEq` inputs gives `ApproxEq` outputs. -/
private theorem transportChain_congr_map {n h r : Nat} (T : IntegralTower n h r) (hDeg : AllDegGeTwo T)
    {aBound excMin dvOut coeffStep : Rational} (hAB : 1 ≤ aBound) (hExc : 0 < excMin) (hDv : 0 < dvOut)
    (hStepReq : coeffStep ≤ stepReq T aBound excMin dvOut)
    (f1 f2 : Canonical → Fin n → Canonical) (hF : ∀ w j, f1 w j = f2 w j)
    (u0 : Canonical) (rest : List Canonical)
    (hB1 : ∀ a ∈ (u0 :: rest).map f1, ∀ j, normSq (a j) ≤ aBound)
    (hG1 : ∀ a ∈ (u0 :: rest).map f1, excMin ≤ normSq ((integralTowerGapPoly T).eval a))
    (hS1 : AdjacentSteps (StepClose coeffStep) ((u0 :: rest).map f1))
    (hB2 : ∀ a ∈ (u0 :: rest).map f2, ∀ j, normSq (a j) ≤ aBound)
    (hG2 : ∀ a ∈ (u0 :: rest).map f2, excMin ≤ normSq ((integralTowerGapPoly T).eval a))
    (hS2 : AdjacentSteps (StepClose coeffStep) ((u0 :: rest).map f2))
    (v1 v2 : Fin h → BallValue)
    (hv1 : ValidIntegral ringEval T (f1 u0) v1) (hv2 : ValidIntegral ringEval T (f2 u0) v2)
    (hVeq : ∀ i, ApproxEq (v1 i) (v2 i)) :
    ∀ i, ApproxEq
      ((transportChain T hDeg hAB hExc hDv hStepReq (f1 u0) (rest.map f1) hB1 hG1 hS1 v1 hv1).val i)
      ((transportChain T hDeg hAB hExc hDv hStepReq (f2 u0) (rest.map f2) hB2 hG2 hS2 v2 hv2).val i) := by
  induction rest generalizing u0 v1 v2 with
  | nil =>
      intro i
      have hL : (transportChain T hDeg hAB hExc hDv hStepReq (f1 u0) [] hB1 hG1 hS1 v1 hv1).val = v1 :=
        transportChain_nil T hDeg hAB hExc hDv hStepReq (f1 u0) hB1 hG1 hS1 v1 hv1
      have hR : (transportChain T hDeg hAB hExc hDv hStepReq (f2 u0) [] hB2 hG2 hS2 v2 hv2).val = v2 :=
        transportChain_nil T hDeg hAB hExc hDv hStepReq (f2 u0) hB2 hG2 hS2 v2 hv2
      change ApproxEq ((transportChain T hDeg hAB hExc hDv hStepReq (f1 u0) [] hB1 hG1 hS1 v1 hv1).val i)
        ((transportChain T hDeg hAB hExc hDv hStepReq (f2 u0) [] hB2 hG2 hS2 v2 hv2).val i)
      rw [hL, hR]
      exact hVeq i
  | cons u1 tl ih =>
      obtain ⟨hSA1, hSR1⟩ := hS1
      obtain ⟨hSA2, hSR2⟩ := hS2
      let st1 := stepTower T hDeg hAB hExc hDv (f1 u0) (f1 u1)
        (hB1 _ (.head _)) (hB1 _ (.tail _ (.head _)))
        (hG1 _ (.head _)) (hG1 _ (.tail _ (.head _))) (fun j => (hSA1 j).trans hStepReq) v1 hv1
      let st2 := stepTower T hDeg hAB hExc hDv (f2 u0) (f2 u1)
        (hB2 _ (.head _)) (hB2 _ (.tail _ (.head _)))
        (hG2 _ (.head _)) (hG2 _ (.tail _ (.head _))) (fun j => (hSA2 j).trans hStepReq) v2 hv2
      have hSt1AtV2 : ValidIntegral ringEval T (f2 u1) st1.val :=
        validIntegral_congr_a T st1.property.1 (hF u1)
      have hStepEq : ∀ i, ApproxEq (st1.val i) (st2.val i) :=
        validIntegral_unique_near T hDeg hAB hExc (f2 u1)
          (hB2 _ (.tail _ (.head _))) (hG2 _ (.tail _ (.head _))) v2 st1.val st2.val
          hSt1AtV2 st2.property.1
          (fun i => BallValue.NormSqLe.congr (BallValue.sub_congr (approxEq_refl _) (hVeq i))
            (BallValue.NormSqLe.mono (st1.property.2 i) (Basic.min_le_right _ _)))
          (fun i => BallValue.NormSqLe.mono (st2.property.2 i) (Basic.min_le_right _ _))
      intro i
      have hL := transportChain_cons T hDeg hAB hExc hDv hStepReq (f1 u0) (f1 u1) (tl.map f1)
        hB1 hG1 ⟨hSA1, hSR1⟩ v1 hv1
      have hR := transportChain_cons T hDeg hAB hExc hDv hStepReq (f2 u0) (f2 u1) (tl.map f2)
        hB2 hG2 ⟨hSA2, hSR2⟩ v2 hv2
      change ApproxEq ((transportChain T hDeg hAB hExc hDv hStepReq (f1 u0) (f1 u1 :: tl.map f1)
          hB1 hG1 ⟨hSA1, hSR1⟩ v1 hv1).val i)
        ((transportChain T hDeg hAB hExc hDv hStepReq (f2 u0) (f2 u1 :: tl.map f2)
          hB2 hG2 ⟨hSA2, hSR2⟩ v2 hv2).val i)
      rw [hL, hR]
      exact ih u1
        (fun a ha => hB1 a (.tail _ ha)) (fun a ha => hG1 a (.tail _ ha)) hSR1
        (fun a ha => hB2 a (.tail _ ha)) (fun a ha => hG2 a (.tail _ ha)) hSR2
        st1.val st2.val st1.property.1 st2.property.1 hStepEq i

private theorem list_map_adjacentSteps {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (hf : ∀ x y, R x y → S (f x) (f y)) :
    {xs : List α} → AdjacentSteps R xs → AdjacentSteps S (xs.map f)
  | [], _ => True.intro
  | [_], _ => True.intro
  | x :: y :: _rest, ⟨hxy, hrest⟩ => ⟨hf x y hxy, list_map_adjacentSteps f hf hrest⟩

private theorem list_map_getLast? {α β : Type} (f : α → β) :
    (xs : List α) → (xs.map f).getLast? = xs.getLast?.map f
  | [] => rfl
  | [_] => rfl
  | _ :: y :: rest => list_map_getLast? f (y :: rest)

private theorem list_map_head? {α β : Type} (f : α → β) :
    (xs : List α) → (xs.map f).head? = xs.head?.map f
  | [] => rfl
  | _ :: _ => rfl

private theorem list_mem_map_elim {α β : Type} {f : α → β} :
    {xs : List α} → ∀ {b : β}, b ∈ xs.map f → ∃ a ∈ xs, f a = b
  | [], _, h => nomatch h
  | a :: rest, b, h => by
      cases h with
      | head => exact ⟨a, .head _, rfl⟩
      | tail _ ht =>
          obtain ⟨x, hx, hEq⟩ := list_mem_map_elim ht
          exact ⟨x, .tail _ hx, hEq⟩

/-! ## Integral-tower monodromy lifting and root-fixing theorems -/

/-- Core monodromy lift for any regular `IntegralTower`: given a distinct root tuple `p` where
`((integralTowerGapPoly T * outDen) * resDecomp.coeff).eval (vietaCoeffs p) ≠ 0`, a valid state
`v0` whose output matches root `p k0`, and any finite permutation family `perms`, the tower's
solvable monodromy action partially lifts `Action.generated perms` with initial observation `k0`. -/
private theorem integral_tower_monodromy_obs_lifts {n h r m : Nat}
    (T : IntegralTower n h r) (hDeg : AllDegGeTwo T)
    (outNum : AlgElem n r) (outDen : BasePoly n)
    (p : Fin n → Canonical) (hpDist : ∀ i j : Fin n, i ≠ j → p i ≠ p j)
    (hEloop0 : (towerLoopExceptionalPoly T outNum outDen).eval (vietaCoeffs p) ≠ 0)
    (v0 : Fin h → BallValue) (hV0 : ValidIntegral ringEval T (vietaCoeffs p) v0)
    (k0 : Fin n) (hk0 : ApproxEq (branchOutput T outNum outDen (vietaCoeffs p) v0) (ofGaussian (p k0)))
    (perms : Fin m → Bijection n n) :
    ∃ (cnt : Nat) (srcAct : Action cnt) (obs : Fin cnt → Option (Fin n)) (s0 : Fin cnt),
      Action.Trivial (Bijection.derivedAt srcAct h) ∧
      OptionLifts srcAct (Action.generated perms) obs ∧
      obs s0 = some k0 := by
  let a0 := vietaCoeffs p
  let resElem := monicResidualElem T outNum outDen
  let resDecomp := lowestTermDecomp (charPoly (mulMat T resElem)) (charPoly_terms_ne_nil _ basePoly_one_ne_zero)
  let Eloop : BasePoly n := (integralTowerGapPoly T * outDen) * resDecomp.coeff
  have hEloop0' : Eloop.eval a0 ≠ 0 := hEloop0
  have hOutDen0 : outDen.eval a0 ≠ 0 := eval_ne_zero_right_of_mul (eval_ne_zero_left_of_mul hEloop0')
  have hResV0 : IsZero (evalAlg ringEval T a0 v0 resElem) :=
    isZero_res_of_branchOutput_root T outNum outDen p hOutDen0 v0 hV0 k0 hk0
  let vLoops : (g : Fin m) → VietaLoop p (perms g) Eloop := fun g =>
    buildVietaLoop p (perms g) Eloop
      ((eval_discriminantSparse_ne_zero_iff p).mpr hpDist) hEloop0'
  -- Uniform root and coefficient box bounds across all `m` loops
  let wMax : Rational := finMaxRat fun g => routeMaxNormSq (vLoops g).route
  have hwMax1 : 1 ≤ wMax := one_le_finMaxRat _
  let pMax : Rational := finMaxRat fun k => normSq (p k)
  have hpMax1 : 1 ≤ pMax := one_le_finMaxRat _
  let dMax : Rational := finMaxRat fun g => maxRootDisplacementSq p (perms g) n
  have hdMax1 : 1 ≤ dMax := one_le_finMaxRat _
  let rootMax : Rational := 2 * (pMax + wMax * dMax)
  have hRootMax1 : 1 ≤ rootMax := by
    have hWD : 1 ≤ wMax * dMax := by
      calc (1 : Rational) = 1 * 1 := by ring1
      _ ≤ wMax * dMax := mul_le_mul_direct hwMax1 hdMax1 (by decide +kernel) (rat_nonneg_of_one_le hwMax1)
    have hSum : 1 ≤ pMax + wMax * dMax := by
      calc (1 : Rational) = 1 + 0 := by ring1
      _ ≤ pMax + wMax * dMax := add_le_add_direct hpMax1 (rat_nonneg_of_one_le hWD)
    calc (1 : Rational) = 1 * 1 := by ring1
    _ ≤ 2 * (pMax + wMax * dMax) := mul_le_mul_direct (by decide +kernel) hSum (by decide +kernel) (by decide +kernel)
  let aBound : Rational := finMaxRat fun j => normSqBound (vietaSparse n j) rootMax
  have hAB : 1 ≤ aBound := one_le_finMaxRat _
  let vietaLip : Rational := finMaxRat fun j => lipschitzSqBound (vietaSparse n j) rootMax
  have hVL1 : 1 ≤ vietaLip := one_le_finMaxRat _
  have hVLPos : 0 < vietaLip := rat_pos_of_one_le hVL1
  have hRootLe : ∀ (g : Fin m) (w : Canonical), normSq w ≤ routeMaxNormSq (vLoops g).route →
      ∀ k : Fin n, normSq (rootAt p (perms g) w k) ≤ rootMax := by
    intro g w hw k
    have hWLe : normSq w ≤ wMax := hw.trans (le_finMaxRat (fun g' => routeMaxNormSq (vLoops g').route) g)
    have hPLe : normSq (p k) ≤ pMax := le_finMaxRat (fun k' => normSq (p k')) k
    have hDLe : normSq (p ((perms g).forward k) - p k) ≤ dMax :=
      (maxRootDisplacementSq_ge p (perms g) n k k.isLt).trans
        (le_finMaxRat (fun g' => maxRootDisplacementSq p (perms g') n) g)
    unfold rootAt
    calc normSq (p k + w * (p ((perms g).forward k) - p k))
        ≤ 2 * (normSq (p k) + normSq (w * (p ((perms g).forward k) - p k))) := normSq_add_le_two _ _
    _ = 2 * (normSq (p k) + normSq w * normSq (p ((perms g).forward k) - p k)) := by rw [normSq_mul]
    _ ≤ 2 * (pMax + wMax * dMax) :=
          mul_le_mul_of_nonneg_left_direct
            (add_le_add_direct hPLe (mul_le_mul_direct hWLe hDLe (normSq_nonneg _) (rat_nonneg_of_one_le hwMax1)))
            (by decide +kernel)
  have hPBound : ∀ k : Fin n, normSq (p k) ≤ rootMax := fun k => by
    have hPLe : normSq (p k) ≤ pMax := le_finMaxRat (fun k' => normSq (p k')) k
    have hWDNN : 0 ≤ wMax * dMax := mul_nonneg_direct (rat_nonneg_of_one_le hwMax1) (rat_nonneg_of_one_le hdMax1)
    have hSumGe : pMax ≤ pMax + wMax * dMax := by
      calc pMax = pMax + 0 := by ring1
      _ ≤ pMax + wMax * dMax := add_le_add_direct (le_refl _) hWDNN
    calc normSq (p k) ≤ pMax := hPLe
    _ = 1 * pMax := by ring1
    _ ≤ 2 * (pMax + wMax * dMax) :=
          mul_le_mul_direct (by decide +kernel) hSumGe (rat_nonneg_of_one_le hpMax1) (by decide +kernel)
  have hVietaLe : ∀ r' : Fin n → Canonical, (∀ k, normSq (r' k) ≤ rootMax) →
      ∀ j : Fin n, normSq (vietaCoeffs r' j) ≤ aBound := fun r' hr' j => by
    rw [← eval_vietaSparse r' j]
    exact (normSq_eval_le (vietaSparse n j) (rat_nonneg_of_one_le hRootMax1) r' hr').trans
      (le_finMaxRat (fun j' => normSqBound (vietaSparse n j') rootMax) j)
  have ha0 : ∀ j, normSq (a0 j) ≤ aBound := hVietaLe p hPBound
  -- Uniform separation and factored clearance bounds
  let sep0 := minDistinctSep p
  have hSep0Pos : 0 < sep0 := minDistinctSep_pos p hpDist
  let sepMin : Rational := finMinRat sep0 fun g => routeSepBound (vLoops g).discRoute
  have hSepMinPos : 0 < sepMin := finMinRat_pos _ hSep0Pos fun g => routeSepBound_pos (vLoops g).discRoute
  let excLoop0 := normSq (Eloop.eval a0)
  have hExc0Pos : 0 < excLoop0 := normSq_pos hEloop0
  let excLoopMin : Rational := finMinRat excLoop0 fun g => (vLoops g).excRoute.minBound
  have hExcLoopPos : 0 < excLoopMin := finMinRat_pos _ hExc0Pos fun g => (vLoops g).excRoute.minBound_pos
  have hExcLoop0 : excLoopMin ≤ normSq (Eloop.eval a0) := finMinRat_le_init excLoop0 _
  let left2Min : Rational := excLoopMin / (normSqBound resDecomp.coeff aBound + 1)
  have hLeft2Pos : 0 < left2Min :=
    div_pos_direct hExcLoopPos (lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (by
      calc (1 : Rational) = 0 + 1 := by ring1
      _ ≤ normSqBound resDecomp.coeff aBound + 1 :=
        add_le_add_direct (normSqBound_nonneg _ (rat_nonneg_of_one_le hAB)) (le_refl _)))
  let towerExcMin : Rational := left2Min / (normSqBound outDen aBound + 1)
  have hTExcPos : 0 < towerExcMin :=
    div_pos_direct hLeft2Pos (lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (by
      calc (1 : Rational) = 0 + 1 := by ring1
      _ ≤ normSqBound outDen aBound + 1 :=
        add_le_add_direct (normSqBound_nonneg _ (rat_nonneg_of_one_le hAB)) (le_refl _)))
  let outDenMin : Rational := left2Min / (normSqBound (integralTowerGapPoly T) aBound + 1)
  have hDenMinPos : 0 < outDenMin :=
    div_pos_direct hLeft2Pos (lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (by
      calc (1 : Rational) = 0 + 1 := by ring1
      _ ≤ normSqBound (integralTowerGapPoly T) aBound + 1 :=
        add_le_add_direct (normSqBound_nonneg _ (rat_nonneg_of_one_le hAB)) (le_refl _)))
  let resCMin : Rational := excLoopMin / (normSqBound (integralTowerGapPoly T * outDen) aBound + 1)
  have hResCMinPos : 0 < resCMin :=
    div_pos_direct hExcLoopPos (lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (by
      calc (1 : Rational) = 0 + 1 := by ring1
      _ ≤ normSqBound (integralTowerGapPoly T * outDen) aBound + 1 :=
        add_le_add_direct (normSqBound_nonneg _ (rat_nonneg_of_one_le hAB)) (le_refl _)))
  have hFactorBounds : ∀ a : Fin n → Canonical, (∀ j, normSq (a j) ≤ aBound) →
      excLoopMin ≤ normSq (Eloop.eval a) →
      towerExcMin ≤ normSq ((integralTowerGapPoly T).eval a) ∧
      outDenMin ≤ normSq (outDen.eval a) ∧
      resCMin ≤ normSq (resDecomp.coeff.eval a) := fun a ha hEL => by
    have hL2 : left2Min ≤ normSq ((integralTowerGapPoly T * outDen).eval a) :=
      normSq_factor_left_ge (integralTowerGapPoly T * outDen) resDecomp.coeff hAB a ha hEL
    exact ⟨normSq_factor_left_ge (integralTowerGapPoly T) outDen hAB a ha hL2,
      normSq_factor_right_ge (integralTowerGapPoly T) outDen hAB a ha hL2,
      normSq_factor_right_ge (integralTowerGapPoly T * outDen) resDecomp.coeff hAB a ha hEL⟩
  have hGap0 := (hFactorBounds a0 ha0 hExcLoop0).1
  have hDen0 := (hFactorBounds a0 ha0 hExcLoop0).2.1
  have hResC0 := (hFactorBounds a0 ha0 hExcLoop0).2.2
  -- Choose `dvOut`, `coeffStep`, and `rootStep` small enough for continuation + residual + root tracking
  let resGap := elemGap T resElem aBound resCMin
  have hResGapPos : 0 < resGap := elemGap_pos T resElem aBound hResCMinPos
  let dvOut : Rational := min
    (resGap / (4 * algElemLipV T resElem aBound))
    ((sepMin * outDenMin) / (128 * algElemLipV T outNum aBound))
  have hDvPos : 0 < dvOut := Basic.lt_min
    (div_pos_direct hResGapPos
      (mul_pos_direct (by decide +kernel) (rat_pos_of_one_le (one_le_algElemLipV T resElem aBound))))
    (div_pos_direct (mul_pos_direct hSepMinPos hDenMinPos)
      (mul_pos_direct (by decide +kernel) (rat_pos_of_one_le (one_le_algElemLipV T outNum aBound))))
  let reqStep := stepReq T aBound towerExcMin dvOut
  have hReqPos : 0 < reqStep := stepReq_pos T hDeg hAB hTExcPos hDvPos
  have hDenLip1Pos : 0 < lipschitzSqBound outDen aBound + 1 :=
    lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (by
      calc (1 : Rational) = 0 + 1 := by ring1
      _ ≤ lipschitzSqBound outDen aBound + 1 :=
        add_le_add_direct (lipschitzSqBound_nonneg outDen (rat_nonneg_of_one_le hAB)) (le_refl _))
  let cs1 := min reqStep (resGap / (4 * algElemLipA T resElem aBound))
  let cs2 := min ((sepMin * outDenMin) / (128 * algElemLipA T outNum aBound))
    ((sepMin * (outDenMin * outDenMin)) / (64 * algElemBound T outNum aBound * (lipschitzSqBound outDen aBound + 1)))
  let coeffStep := min cs1 cs2
  have hCS1Pos : 0 < cs1 := Basic.lt_min hReqPos
    (div_pos_direct hResGapPos
      (mul_pos_direct (by decide +kernel) (rat_pos_of_one_le (one_le_algElemLipA T resElem aBound))))
  have hCS2Pos : 0 < cs2 := Basic.lt_min
    (div_pos_direct (mul_pos_direct hSepMinPos hDenMinPos)
      (mul_pos_direct (by decide +kernel) (rat_pos_of_one_le (one_le_algElemLipA T outNum aBound))))
    (div_pos_direct (mul_pos_direct hSepMinPos (mul_pos_direct hDenMinPos hDenMinPos))
      (mul_pos_direct (mul_pos_direct (by decide +kernel) (rat_pos_of_one_le (one_le_algElemBound T outNum aBound)))
        hDenLip1Pos))
  have hCSPos : 0 < coeffStep := Basic.lt_min hCS1Pos hCS2Pos
  have hStepReq : coeffStep ≤ reqStep := (Basic.min_le_left cs1 cs2).trans (Basic.min_le_left _ _)
  let rootStep := min (sepMin / 16) (coeffStep / vietaLip)
  have hRootStepPos : 0 < rootStep := Basic.lt_min
    (div_pos_direct hSepMinPos (by decide +kernel))
    (div_pos_direct hCSPos hVLPos)
  have hVietaStep : ∀ r1 r2 : Fin n → Canonical,
      (∀ k, normSq (r1 k) ≤ rootMax) → (∀ k, normSq (r2 k) ≤ rootMax) →
      (∀ k, normSq (r2 k - r1 k) ≤ rootStep) →
      ∀ j : Fin n, normSq (vietaCoeffs r2 j - vietaCoeffs r1 j) ≤ coeffStep := by
    intro r1 r2 hr1 hr2 hrStep j
    rw [← eval_vietaSparse r2 j, ← eval_vietaSparse r1 j]
    have hL := normSq_eval_sub_le (vietaSparse n j) (rat_nonneg_of_one_le hRootMax1) hRootStepPos.le
      r2 r1 hr2 hr1 hrStep
    have hLLe : lipschitzSqBound (vietaSparse n j) rootMax ≤ vietaLip :=
      le_finMaxRat (fun j' => lipschitzSqBound (vietaSparse n j') rootMax) j
    have hRSLe : rootStep ≤ coeffStep / vietaLip := Basic.min_le_right _ _
    have hCancel : vietaLip * (coeffStep / vietaLip) = coeffStep := by
      rw [div_eq_mul_inv_direct]
      calc vietaLip * (coeffStep * vietaLip⁻¹) = coeffStep * (vietaLip * vietaLip⁻¹) := by ring1
      _ = coeffStep * 1 := by rw [mul_inv_cancel vietaLip hVLPos.ne']
      _ = coeffStep := by ring1
    calc normSq ((vietaSparse n j).eval r2 - (vietaSparse n j).eval r1)
        ≤ lipschitzSqBound (vietaSparse n j) rootMax * rootStep := hL
    _ ≤ vietaLip * rootStep := mul_le_mul_of_nonneg_right_direct hLLe hRootStepPos.le
    _ ≤ vietaLip * (coeffStep / vietaLip) := mul_le_mul_of_nonneg_left_direct hRSLe hVLPos.le
    _ = coeffStep := hCancel
  -- Subdivide each VietaLoop into a `CoeffLoop` without using `funext`
  let traces : (g : Fin m) → SubdividedTrace p (perms g) Eloop
      (routeSepBound (vLoops g).discRoute) (vLoops g).excRoute.minBound rootStep :=
    fun g => (vLoops g).subdivide rootStep hRootStepPos
  let mapVert : (g : Fin m) → Canonical → Fin n → Canonical := fun g w =>
    if w = 0 then a0 else if w = 1 then a0 else vietaCoeffs (rootAt p (perms g) w)
  have hMapVertEq : ∀ (g : Fin m) (w : Canonical) (j : Fin n),
      mapVert g w j = vietaCoeffs (rootAt p (perms g) w) j := fun g w j => by
    dsimp only [mapVert]
    by_cases h0 : w = 0
    · rw [ite_eq_left h0, h0]
      exact (vietaCoeffsRing_congr (rootAt_zero p (perms g)) j).symm
    · rw [ite_eq_right h0]
      by_cases h1 : w = 1
      · rw [ite_eq_left h1, h1]
        exact ((vietaCoeffsRing_congr (rootAt_one p (perms g)) j).trans (vietaCoeffs_perm p (perms g) j)).symm
      · rw [ite_eq_right h1]
  have hEvalEqMap : ∀ (g : Fin m) (P : BasePoly n) (w : Canonical),
      P.eval (mapVert g w) = P.eval (vietaCoeffs (rootAt p (perms g) w)) := fun g P w =>
    P.eval_congr _ _ (hMapVertEq g w)
  let cLoops : Fin m → CoeffLoop T a0 aBound towerExcMin coeffStep := fun g =>
    { points := (traces g).vertices.map (mapVert g)
      starts := by
        rw [list_map_head?, (traces g).starts_zero]
        change some (if (0 : Canonical) = 0 then a0 else _) = some a0
        rw [ite_eq_left rfl]
      ends := by
        rw [list_map_getLast?, (traces g).ends_one]
        change some (if (1 : Canonical) = 0 then a0 else if (1 : Canonical) = 1 then a0 else _) = some a0
        have h10 : (1 : Canonical) ≠ 0 := by decide
        rw [ite_eq_right h10, ite_eq_left rfl]
      bounded := fun a ha j => by
        obtain ⟨w, hw, rfl⟩ := list_mem_map_elim ha
        rw [hMapVertEq g w j]
        exact hVietaLe (rootAt p (perms g) w)
          (hRootLe g w ((vLoops g).subdivide_w_normSq_le rootStep hRootStepPos w hw)) j
      gap_clear := fun a ha => by
        obtain ⟨w, hw, rfl⟩ := list_mem_map_elim ha
        rw [hEvalEqMap g (integralTowerGapPoly T) w]
        have hWBound := hRootLe g w ((vLoops g).subdivide_w_normSq_le rootStep hRootStepPos w hw)
        have hEL : excLoopMin ≤ normSq (Eloop.eval (vietaCoeffs (rootAt p (perms g) w))) :=
          (finMinRat_le excLoop0 _ g).trans ((traces g).exc_clear w hw)
        exact (hFactorBounds _ (hVietaLe _ hWBound) hEL).1
      small_steps := by
        have hWithMem : ∀ (xs : List Canonical),
            (∀ w ∈ xs, normSq w ≤ routeMaxNormSq (vLoops g).route) →
            AdjacentSteps (fun w1 w2 => normSq (w2 - w1) ≤ rootStep ∧
              ∀ k, normSq (rootAt p (perms g) w2 k - rootAt p (perms g) w1 k) ≤ rootStep) xs →
            AdjacentSteps (StepClose coeffStep) (xs.map (mapVert g)) := by
          intro xs
          induction xs with
          | nil => intro _ _; exact True.intro
          | cons u tl ih =>
              cases tl with
              | nil => intro _ _; exact True.intro
              | cons v rest =>
                  intro hW ⟨⟨_, hRS⟩, hRest⟩
                  refine ⟨fun j => ?_, ih (fun w hw => hW w (.tail _ hw)) hRest⟩
                  rw [hMapVertEq g v j, hMapVertEq g u j]
                  exact hVietaStep (rootAt p (perms g) u) (rootAt p (perms g) v)
                    (hRootLe g u (hW u (.head _))) (hRootLe g v (hW v (.tail _ (.head _)))) hRS j
        exact hWithMem (traces g).vertices
          ((vLoops g).subdivide_w_normSq_le rootStep hRootStepPos) (traces g).small_steps }
  -- Build the branch table and partial root observation `obs : Fin tab.count → Option (Fin n)`
  let tab := buildTowerTable T hDeg hAB hTExcPos a0 ha0 hGap0
  let obs : Fin tab.count → Option (Fin n) := fun s =>
    match decideAlgElemZeroOrGap T resElem hAB hResCMinPos a0 ha0 hResC0 (tab.state s) (tab.valid s) with
    | PSum.inr _ => none
    | PSum.inl hResZ =>
        let hMonic := isZero_evalGenericMonic_of_res_zero T outNum outDen a0 (tab.state s) (tab.valid s) hOutDen0 hResZ
        some (findMatchingVietaRoot p hSep0Pos (fun _ _ hNe => minDistinctSep_le p hNe)
          (branchOutput T outNum outDen a0 (tab.state s)) hMonic).val
  have hObsSome : ∀ (s : Fin tab.count) (k : Fin n),
      IsZero (evalAlg ringEval T a0 (tab.state s) resElem) →
      ApproxEq (branchOutput T outNum outDen a0 (tab.state s)) (ofGaussian (p k)) →
      obs s = some k := fun s k hResZ hOutK => by
    dsimp only [obs]
    cases hDec : decideAlgElemZeroOrGap T resElem hAB hResCMinPos a0 ha0 hResC0 (tab.state s) (tab.valid s) with
    | inr hGe => exact False.elim (not_isZero_of_normSqGe hResGapPos hGe hResZ)
    | inl hZ =>
        apply congrArg some
        let matched := findMatchingVietaRoot p hSep0Pos (fun _ _ hNe => minDistinctSep_le p hNe)
          (branchOutput T outNum outDen a0 (tab.state s))
          (isZero_evalGenericMonic_of_res_zero T outNum outDen a0 (tab.state s) (tab.valid s) hOutDen0 hZ)
        by_cases hEq : matched.val = k
        · exact hEq
        · have hApp := approxEq_trans (approxEq_symm matched.property) hOutK
          have hSubZ : IsZero (sub (ofGaussian (p matched.val)) (ofGaussian (p k))) :=
            approxEq_trans (BallValue.sub_congr hApp (approxEq_refl _)) (BallValue.sub_self _)
          exact False.elim (not_isZero_of_normSqGe hSep0Pos
            (normSqGe_ofGaussian_sub (minDistinctSep_le p hEq)) hSubZ)
  have hObsNone : ∀ s : Fin tab.count,
      ¬ IsZero (evalAlg ringEval T a0 (tab.state s) resElem) → obs s = none := fun s hNz => by
    dsimp only [obs]
    cases hDec : decideAlgElemZeroOrGap T resElem hAB hResCMinPos a0 ha0 hResC0 (tab.state s) (tab.valid s) with
    | inl hZ => exact False.elim (hNz hZ)
    | inr _ => rfl
  -- Prove `OptionRelated obs (loopBijection ... (cLoops g)) (perms g)` for each generator `g`
  have hGenRel : ∀ g : Fin m, OptionRelated obs
      (loopBijection T hDeg hAB hTExcPos hDvPos hStepReq ha0 hGap0 (cLoops g)) (perms g) := by
    intro g s
    cases hVerts : (traces g).vertices with
    | nil => exact False.elim (by have hs := (traces g).starts_zero; rw [hVerts] at hs; exact nomatch hs)
    | cons w1 wtl =>
        have hw1 : w1 = 0 := Option.some.inj (by have hs := (traces g).starts_zero; rwa [hVerts] at hs)
        subst hw1
        have hwEnd : ((0 : Canonical) :: wtl).getLast (by intro he; cases he) = 1 := by
          have he := (traces g).ends_one; rw [hVerts] at he
          have hGL : ∀ (x : Canonical) (ys : List Canonical),
              (x :: ys).getLast? = some ((x :: ys).getLast (by intro h; cases h)) := by
            intro x ys; induction ys generalizing x with | nil => rfl | cons y zs ih => exact ih y
          rw [hGL 0 wtl] at he
          exact Option.some.inj he
        have hWMem : ∀ w ∈ (0 : Canonical) :: wtl, normSq w ≤ routeMaxNormSq (vLoops g).route := fun w hw =>
          (vLoops g).subdivide_w_normSq_le rootStep hRootStepPos w (by rw [hVerts]; exact hw)
        have hA : ∀ w ∈ (0 : Canonical) :: wtl, ∀ j, normSq (vietaCoeffs (rootAt p (perms g) w) j) ≤ aBound :=
          fun w hw => hVietaLe _ (hRootLe g w (hWMem w hw))
        have hFAll : ∀ w ∈ (0 : Canonical) :: wtl,
            towerExcMin ≤ normSq ((integralTowerGapPoly T).eval (vietaCoeffs (rootAt p (perms g) w))) ∧
            outDenMin ≤ normSq (outDen.eval (vietaCoeffs (rootAt p (perms g) w))) ∧
            resCMin ≤ normSq (resDecomp.coeff.eval (vietaCoeffs (rootAt p (perms g) w))) := fun w hw =>
          hFactorBounds _ (hA w hw)
            ((finMinRat_le excLoop0 _ g).trans ((traces g).exc_clear w (by rw [hVerts]; exact hw)))
        have hSepAll : ∀ w ∈ (0 : Canonical) :: wtl, ∀ i j : Fin n, i ≠ j →
            sepMin ≤ normSq (rootAt p (perms g) w i - rootAt p (perms g) w j) := fun w hw i j hNe =>
          (finMinRat_le sep0 _ g).trans ((traces g).separated w (by rw [hVerts]; exact hw) i j hNe)
        have hWSteps : AdjacentSteps (fun u1 u2 =>
            (∀ j, normSq (vietaCoeffs (rootAt p (perms g) u2) j -
                vietaCoeffs (rootAt p (perms g) u1) j) ≤ coeffStep) ∧
            (∀ k, normSq (rootAt p (perms g) u2 k - rootAt p (perms g) u1 k) ≤ sepMin / 16))
            ((0 : Canonical) :: wtl) := by
          have hAux : ∀ (xs : List Canonical),
              (∀ w ∈ xs, normSq w ≤ routeMaxNormSq (vLoops g).route) →
              AdjacentSteps (fun u1 u2 => normSq (u2 - u1) ≤ rootStep ∧
                ∀ k, normSq (rootAt p (perms g) u2 k - rootAt p (perms g) u1 k) ≤ rootStep) xs →
              AdjacentSteps (fun u1 u2 =>
                (∀ j, normSq (vietaCoeffs (rootAt p (perms g) u2) j -
                    vietaCoeffs (rootAt p (perms g) u1) j) ≤ coeffStep) ∧
                (∀ k, normSq (rootAt p (perms g) u2 k - rootAt p (perms g) u1 k) ≤ sepMin / 16)) xs := by
            intro xs; induction xs with
            | nil => intro _ _; exact True.intro
            | cons u tl ih =>
                cases tl with
                | nil => intro _ _; exact True.intro
                | cons v r' =>
                    intro hWM ⟨⟨_, hRS⟩, hRest⟩
                    exact ⟨⟨hVietaStep _ _ (hRootLe g u (hWM u (.head _)))
                          (hRootLe g v (hWM v (.tail _ (.head _)))) hRS,
                        fun k => (hRS k).trans (Basic.min_le_left _ _)⟩,
                      ih (fun w hw => hWM w (.tail _ hw)) hRest⟩
          exact hAux _ hWMem (by rw [← hVerts]; exact (traces g).small_steps)
        -- Compare `transportChain` along `mapVert g` vs along `fun w => vietaCoeffs (rootAt p (perms g) w)`
        have hBListV : ∀ a ∈ ((0 : Canonical) :: wtl).map (fun w => vietaCoeffs (rootAt p (perms g) w)),
            ∀ j, normSq (a j) ≤ aBound := fun a ha => by
          obtain ⟨w, hw, rfl⟩ := list_mem_map_elim ha; exact hA w hw
        have hGListV : ∀ a ∈ ((0 : Canonical) :: wtl).map (fun w => vietaCoeffs (rootAt p (perms g) w)),
            towerExcMin ≤ normSq ((integralTowerGapPoly T).eval a) := fun a ha => by
          obtain ⟨w, hw, rfl⟩ := list_mem_map_elim ha; exact (hFAll w hw).1
        have hSListV : AdjacentSteps (StepClose coeffStep)
            (((0 : Canonical) :: wtl).map (fun w => vietaCoeffs (rootAt p (perms g) w))) :=
          list_map_adjacentSteps _ (fun _ _ h => h.1) hWSteps
        have hPtsC : (cLoops g).points = a0 :: wtl.map (mapVert g) := by
          change ((traces g).vertices.map (mapVert g)) = _
          rw [hVerts]
          change (if (0 : Canonical) = 0 then a0 else _) :: _ = _
          rw [ite_eq_left rfl]
        have hBC : ∀ a ∈ a0 :: wtl.map (mapVert g), ∀ j, normSq (a j) ≤ aBound := fun a ha =>
          (cLoops g).bounded a (by rw [hPtsC]; exact ha)
        have hGC : ∀ a ∈ a0 :: wtl.map (mapVert g),
            towerExcMin ≤ normSq ((integralTowerGapPoly T).eval a) := fun a ha =>
          (cLoops g).gap_clear a (by rw [hPtsC]; exact ha)
        have hSC : AdjacentSteps (StepClose coeffStep) (a0 :: wtl.map (mapVert g)) := by
          rw [← hPtsC]; exact (cLoops g).small_steps
        have hFwdC := loopBijection_forward_spec T hDeg hAB hTExcPos hDvPos hStepReq ha0 hGap0 (cLoops g)
          hPtsC rfl hBC hGC hSC s
        -- Because `mapVert g w` and `vietaCoeffs (rootAt p (perms g) w)` agree pointwise at every `j`,
        -- transporting along the two pointwise-equal coefficient chains gives `ApproxEq` terminal states!
        have hValAt0 : ValidIntegral ringEval T (vietaCoeffs (rootAt p (perms g) 0)) (tab.state s) := by
          have hPtEq : ∀ j, a0 j = vietaCoeffs (rootAt p (perms g) 0) j := fun j =>
            (vietaCoeffsRing_congr (rootAt_zero p (perms g)) j).symm
          exact validIntegral_congr_a T (tab.valid s) hPtEq
        have hTrack := chain_tracks_root T hDeg outNum outDen p (perms g)
          (sc := ⟨aBound, towerExcMin, outDenMin, resCMin, sepMin, dvOut, coeffStep⟩)
          ⟨hAB, hTExcPos, hDenMinPos, hResCMinPos, hSepMinPos, hDvPos, hCSPos⟩
          ⟨hStepReq, Basic.min_le_left _ _, (Basic.min_le_left cs1 cs2).trans (Basic.min_le_right _ _),
            Basic.min_le_right _ _, (Basic.min_le_right cs1 cs2).trans (Basic.min_le_left _ _),
            (Basic.min_le_right cs1 cs2).trans (Basic.min_le_right _ _)⟩
          0 wtl hA (fun w hw => (hFAll w hw).1) (fun w hw => (hFAll w hw).2.1) (fun w hw => (hFAll w hw).2.2)
          hSepAll hWSteps hBListV hGListV hSListV (tab.state s) hValAt0
        -- Compare `transportChain` along `mapVert g` vs `vietaCoeffs (rootAt p (perms g) _)`
        have hMap0Eq : mapVert g 0 = a0 := by
          dsimp only [mapVert]; rw [ite_eq_left rfl]
        have hEndEq : ∀ i, ApproxEq
            (tab.state ((loopBijection T hDeg hAB hTExcPos hDvPos hStepReq ha0 hGap0 (cLoops g)).forward s) i)
            ((transportChain T hDeg hAB hTExcPos hDvPos hStepReq (vietaCoeffs (rootAt p (perms g) 0))
              (wtl.map (fun w => vietaCoeffs (rootAt p (perms g) w)))
              hBListV hGListV hSListV (tab.state s) hValAt0).val i) := by
          have hB1 : ∀ a ∈ ((0 : Canonical) :: wtl).map (mapVert g), ∀ j, normSq (a j) ≤ aBound := by
            change ∀ a ∈ mapVert g 0 :: wtl.map (mapVert g), _; rw [hMap0Eq]; exact hBC
          have hG1 : ∀ a ∈ ((0 : Canonical) :: wtl).map (mapVert g),
              towerExcMin ≤ normSq ((integralTowerGapPoly T).eval a) := by
            change ∀ a ∈ mapVert g 0 :: wtl.map (mapVert g), _; rw [hMap0Eq]; exact hGC
          have hS1 : AdjacentSteps (StepClose coeffStep) (((0 : Canonical) :: wtl).map (mapVert g)) := by
            change AdjacentSteps (StepClose coeffStep) (mapVert g 0 :: wtl.map (mapVert g)); rw [hMap0Eq]; exact hSC
          have hV1 : ValidIntegral ringEval T (mapVert g 0) (tab.state s) := by
            rw [hMap0Eq]; exact tab.valid s
          have hC := transportChain_congr_map T hDeg hAB hTExcPos hDvPos hStepReq
            (mapVert g) (fun w => vietaCoeffs (rootAt p (perms g) w)) (hMapVertEq g)
            0 wtl hB1 hG1 hS1 hBListV hGListV hSListV (tab.state s) (tab.state s) hV1 hValAt0
            (fun _ => approxEq_refl _)
          have hCast : ∀ (aInit : Fin n → Canonical) (hEqA : aInit = a0)
              (hB' : ∀ a ∈ aInit :: wtl.map (mapVert g), ∀ j, normSq (a j) ≤ aBound)
              (hG' : ∀ a ∈ aInit :: wtl.map (mapVert g), towerExcMin ≤ normSq ((integralTowerGapPoly T).eval a))
              (hS' : AdjacentSteps (StepClose coeffStep) (aInit :: wtl.map (mapVert g)))
              (hV' : ValidIntegral ringEval T aInit (tab.state s)),
              ∀ i, ApproxEq
                ((transportChain T hDeg hAB hTExcPos hDvPos hStepReq a0 (wtl.map (mapVert g))
                  hBC hGC hSC (tab.state s) (tab.valid s)).val i)
                ((transportChain T hDeg hAB hTExcPos hDvPos hStepReq aInit (wtl.map (mapVert g))
                  hB' hG' hS' (tab.state s) hV').val i) := by
            intro aInit hEqA; subst hEqA
            intro _ _ _ _ i; exact approxEq_refl _
          intro i
          exact approxEq_trans (approxEq_symm (hFwdC i))
            (approxEq_trans (hCast (mapVert g 0) hMap0Eq hB1 hG1 hS1 hV1 i) (hC i))
        let bij := loopBijection T hDeg hAB hTExcPos hDvPos hStepReq ha0 hGap0 (cLoops g)
        let tcV := transportChain T hDeg hAB hTExcPos hDvPos hStepReq (vietaCoeffs (rootAt p (perms g) 0))
          (wtl.map (fun w => vietaCoeffs (rootAt p (perms g) w)))
          hBListV hGListV hSListV (tab.state s) hValAt0
        let wEnd : Canonical := ((0 : Canonical) :: wtl).getLast (by intro h; cases h)
        have hEndA0 : ∀ j, a0 j = vietaCoeffs (rootAt p (perms g) wEnd) j := by
          intro j
          change a0 j = vietaCoeffs (rootAt p (perms g) (((0 : Canonical) :: wtl).getLast (by intro h; cases h))) j
          rw [hwEnd]
          exact ((vietaCoeffsRing_congr (rootAt_one p (perms g)) j).trans (vietaCoeffs_perm p (perms g) j)).symm
        have hResStartEq : ApproxEq (evalAlg ringEval T a0 (tab.state s) resElem)
            (evalAlg ringEval T (vietaCoeffs (rootAt p (perms g) 0)) (tab.state s) resElem) :=
          evalAlg_congr_a T (tab.state s) resElem (fun j => (vietaCoeffsRing_congr (rootAt_zero p (perms g)) j).symm)
        have hResEndEq : ApproxEq (evalAlg ringEval T a0 (tab.state (bij.forward s)) resElem)
            (evalAlg ringEval T (vietaCoeffs (rootAt p (perms g) wEnd)) tcV.val resElem) :=
          approxEq_trans (evalAlg_congr_a T (tab.state (bij.forward s)) resElem hEndA0)
            (evalAlg_congr_v ringEval T _ hEndEq resElem)
        cases hDec : decideAlgElemZeroOrGap T resElem hAB hResCMinPos a0 ha0 hResC0 (tab.state s) (tab.valid s) with
        | inr hGe =>
            have hNzS : ¬ IsZero (evalAlg ringEval T a0 (tab.state s) resElem) :=
              not_isZero_of_normSqGe hResGapPos hGe
            have hNzFwd : ¬ IsZero (evalAlg ringEval T a0 (tab.state (bij.forward s)) resElem) := fun hZFwd =>
              hNzS (approxEq_trans hResStartEq (hTrack.1.mpr (approxEq_trans (approxEq_symm hResEndEq) hZFwd)))
            rw [hObsNone s hNzS, hObsNone (bij.forward s) hNzFwd]
            rfl
        | inl hZ0 =>
            have hZStart : IsZero (evalAlg ringEval T (vietaCoeffs (rootAt p (perms g) 0)) (tab.state s) resElem) :=
              approxEq_trans (approxEq_symm hResStartEq) hZ0
            have hZFwd : IsZero (evalAlg ringEval T a0 (tab.state (bij.forward s)) resElem) :=
              approxEq_trans hResEndEq (hTrack.1.mp hZStart)
            let matched := findMatchingVietaRoot p hSep0Pos (fun _ _ hNe => minDistinctSep_le p hNe)
              (branchOutput T outNum outDen a0 (tab.state s))
              (isZero_evalGenericMonic_of_res_zero T outNum outDen a0 (tab.state s) (tab.valid s) hOutDen0 hZ0)
            have hObsS : obs s = some matched.val := hObsSome s matched.val hZ0 matched.property
            have hOutStartEq : ApproxEq
                (branchOutput T outNum outDen (vietaCoeffs (rootAt p (perms g) 0)) (tab.state s))
                (ofGaussian (rootAt p (perms g) 0 matched.val)) := by
              rw [rootAt_zero]
              have hNumE := evalAlg_congr_a T (tab.state s) outNum
                (fun j => (vietaCoeffsRing_congr (rootAt_zero p (perms g)) j).symm)
              have hDenE : outDen.eval (vietaCoeffs (rootAt p (perms g) 0)) = outDen.eval a0 :=
                outDen.eval_congr _ _ (fun j => vietaCoeffsRing_congr (rootAt_zero p (perms g)) j)
              have hBrE : ApproxEq (branchOutput T outNum outDen (vietaCoeffs (rootAt p (perms g) 0)) (tab.state s))
                  (branchOutput T outNum outDen a0 (tab.state s)) := by
                unfold branchOutput
                rw [hDenE]
                exact BallValue.mul_congr (approxEq_symm hNumE) (approxEq_refl _)
              exact approxEq_trans hBrE matched.property
            have hOutEndV := hTrack.2 hZStart matched.val hOutStartEq
            have hOutEndEq : ApproxEq (branchOutput T outNum outDen a0 (tab.state (bij.forward s)))
                (ofGaussian (p ((perms g).forward matched.val))) := by
              have hNumE : ApproxEq (evalAlg ringEval T a0 (tab.state (bij.forward s)) outNum)
                  (evalAlg ringEval T (vietaCoeffs (rootAt p (perms g) wEnd)) tcV.val outNum) :=
                approxEq_trans (evalAlg_congr_a T (tab.state (bij.forward s)) outNum hEndA0)
                  (evalAlg_congr_v ringEval T _ hEndEq outNum)
              have hDenE : outDen.eval a0 = outDen.eval (vietaCoeffs (rootAt p (perms g) wEnd)) :=
                outDen.eval_congr _ _ hEndA0
              have hBrE : ApproxEq (branchOutput T outNum outDen a0 (tab.state (bij.forward s)))
                  (branchOutput T outNum outDen (vietaCoeffs (rootAt p (perms g) wEnd)) tcV.val) := by
                unfold branchOutput
                rw [hDenE]
                exact BallValue.mul_congr hNumE (approxEq_refl _)
              have hR1 : rootAt p (perms g) wEnd matched.val = p ((perms g).forward matched.val) := by
                change rootAt p (perms g) (((0 : Canonical) :: wtl).getLast (by intro h; cases h)) matched.val = _
                rw [hwEnd, rootAt_one]
              rw [hR1] at hOutEndV
              exact approxEq_trans hBrE hOutEndV
            rw [hObsS, hObsSome (bij.forward s) ((perms g).forward matched.val) hZFwd hOutEndEq]
            rfl
  -- Locate the initial branch `s0` corresponding to `v0` with `obs s0 = some k0`
  let s0Sub := tab.lookup v0 hV0
  let s0 := s0Sub.val
  have hRes0 : IsZero (evalAlg ringEval T a0 (tab.state s0) resElem) :=
    approxEq_trans (evalAlg_congr_v ringEval T a0 (fun i => approxEq_symm (s0Sub.property i)) resElem) hResV0
  have hOutS0 : ApproxEq (branchOutput T outNum outDen a0 (tab.state s0)) (ofGaussian (p k0)) := by
    have hNumEq : ApproxEq (evalAlg ringEval T a0 (tab.state s0) outNum) (evalAlg ringEval T a0 v0 outNum) :=
      evalAlg_congr_v ringEval T a0 (fun i => approxEq_symm (s0Sub.property i)) outNum
    exact approxEq_trans (BallValue.mul_congr hNumEq (approxEq_refl _)) hk0
  have hObsS0 : obs s0 = some k0 := hObsSome s0 k0 hRes0 hOutS0
  refine ⟨tab.count, towerMonodromyAction T hDeg hAB hTExcPos hDvPos hStepReq ha0 hGap0 cLoops,
    obs, s0, tower_monodromy_solvable T hDeg hAB hTExcPos hDvPos hStepReq ha0 hGap0 cLoops,
    OptionLifts.of_generated (fun g => ⟨_, .generator g, hGenRel g⟩), hObsS0⟩

/-- Positive monodromy root-fixing theorem (no transitivity or nonsolvability required):
if a regular `IntegralTower` state `v0` at a distinct root tuple `p` evaluates `outNum / outDen`
to root `p k0`, then for ANY finite family of permutations `perms : Fin m → Bijection n n`, every
element of `Bijection.derivedAt (Action.generated perms) h` fixes `k0`. -/
theorem integral_tower_monodromy_fixes_root {n h r m : Nat}
    (T : IntegralTower n h r) (hDeg : AllDegGeTwo T)
    (outNum : AlgElem n r) (outDen : BasePoly n)
    (p : Fin n → Canonical) (hpDist : ∀ i j : Fin n, i ≠ j → p i ≠ p j)
    (hEloop0 : (towerLoopExceptionalPoly T outNum outDen).eval (vietaCoeffs p) ≠ 0)
    (v0 : Fin h → BallValue) (hV0 : ValidIntegral ringEval T (vietaCoeffs p) v0)
    (k0 : Fin n) (hk0 : ApproxEq (branchOutput T outNum outDen (vietaCoeffs p) v0) (ofGaussian (p k0)))
    (perms : Fin m → Bijection n n) :
    ∀ ⦃perm⦄, (Bijection.derivedAt (Action.generated perms) h).contains perm → perm.forward k0 = k0 := by
  obtain ⟨_, _, _, _, hSolv, hLifts, hObs0⟩ :=
    integral_tower_monodromy_obs_lifts T hDeg outNum outDen p hpDist hEloop0 v0 hV0 k0 hk0 perms
  exact hLifts.fixes_of_trivial hObs0 h hSolv

/-- If a regular `IntegralTower` state `v0` at `p` evaluates to root `p k0` and `Action.generated perms`
acts transitively from `k0`, then `Bijection.derivedAt (Action.generated perms) h` is pointwise trivial. -/
theorem integral_tower_monodromy_trivial_of_transitive {n h r m : Nat}
    (T : IntegralTower n h r) (hDeg : AllDegGeTwo T)
    (outNum : AlgElem n r) (outDen : BasePoly n)
    (p : Fin n → Canonical) (hpDist : ∀ i j : Fin n, i ≠ j → p i ≠ p j)
    (hEloop0 : (towerLoopExceptionalPoly T outNum outDen).eval (vietaCoeffs p) ≠ 0)
    (v0 : Fin h → BallValue) (hV0 : ValidIntegral ringEval T (vietaCoeffs p) v0)
    (k0 : Fin n) (hk0 : ApproxEq (branchOutput T outNum outDen (vietaCoeffs p) v0) (ofGaussian (p k0)))
    (perms : Fin m → Bijection n n)
    (hTrans : ∀ k : Fin n, ∃ perm, (Action.generated perms).contains perm ∧ perm.forward k0 = k) :
    Action.Trivial (Bijection.derivedAt (Action.generated perms) h) := by
  obtain ⟨_, _, _, _, hSolv, hLifts, hObs0⟩ :=
    integral_tower_monodromy_obs_lifts T hDeg outNum outDen p hpDist hEloop0 v0 hV0 k0 hk0 perms
  exact hLifts.trivial_derivedAt (hLifts.surjective_of_transitive hObs0 hTrans) h hSolv

/-! ## Formula exceptional locus, root-fixing, and general nonsolvable-monodromy obstruction -/

/-- Explicit nonzero exceptional polynomial `E_Phi : BasePoly n` extracted by Drazin elimination of `Phi`. -/
def formulaExceptionalPoly {n h : Nat} (Phi : RadicalFormula n h) : BasePoly n :=
  match eliminateFormula.{0} Phi with
  | .invalid E .. => E
  | .regular _ _ _ _ _ _ _ _ E .. => E

/-- `formulaExceptionalPoly Phi` is nonzero for every radical formula `Phi`. -/
theorem formulaExceptionalPoly_ne_zero {n h : Nat} (Phi : RadicalFormula n h) :
    formulaExceptionalPoly Phi ≠ 0 := by
  unfold formulaExceptionalPoly
  cases eliminateFormula.{0} Phi with
  | invalid _ hENz _ => exact hENz
  | regular _ _ _ _ _ _ _ _ _ hENz _ _ _ _ _ => exact hENz

/-- Positive monodromy root-fixing theorem for any `RadicalFormula n h` (no transitivity or
nonsolvability required): if a valid evaluation `(u0, val0)` of `Phi` at a distinct root tuple
`p` avoiding `formulaExceptionalPoly Phi` matches root `p k0`, then for ANY finite permutation
family `perms : Fin m → Bijection n n`, every element of `Bijection.derivedAt (Action.generated perms) h`
fixes `k0`. -/
theorem radical_formula_monodromy_fixes_root {n h m : Nat} (Phi : RadicalFormula n h)
    (p : Fin n → Canonical) (hpDist : ∀ i j : Fin n, i ≠ j → p i ≠ p j)
    (hEp : (formulaExceptionalPoly Phi).eval (vietaCoeffs p) ≠ 0)
    (u0 : Fin h → BallValue) (val0 : BallValue)
    (hVal0 : Phi.tower.ValidIn ringEval.toEvalStructure (fun k => ofGaussian (vietaCoeffs p k)) u0)
    (hOut0 : Phi.output.EvalIn ringEval.toEvalStructure
      (combineEnv (fun k => ofGaussian (vietaCoeffs p k)) u0) val0)
    (k0 : Fin n) (hk0 : ApproxEq val0 (ofGaussian (p k0)))
    (perms : Fin m → Bijection n n) :
    ∀ ⦃perm⦄, (Bijection.derivedAt (Action.generated perms) h).contains perm → perm.forward k0 = k0 := by
  unfold formulaExceptionalPoly at hEp
  cases hElim : eliminateFormula Phi with
  | invalid Eelim _ hRefute =>
      rw [hElim] at hEp
      exact False.elim (hRefute ringEval (vietaCoeffs p) u0 val0 hEp hVal0 hOut0)
  | regular r T hDeg scales _ outNum outDen _ Eelim _ _ outDenDiv towerGapDiv resGapDiv sound =>
      rw [hElim] at hEp
      let a0 := vietaCoeffs p
      have hEloop0 : (towerLoopExceptionalPoly T outNum outDen).eval a0 ≠ 0 := by
        unfold towerLoopExceptionalPoly
        rw [basePoly_eval_mul, basePoly_eval_mul]
        exact mul_ne_zero_direct
          (mul_ne_zero_direct (towerGapDiv a0 hEp) (outDenDiv a0 hEp))
          (resGapDiv a0 hEp)
      obtain ⟨hV0, hOut0Eq⟩ := sound ringEval a0 u0 val0 hEp hVal0 hOut0
      let v0 : Fin h → BallValue := fun i => mul (ofGaussian ((scales i).eval a0)) (u0 i)
      have hOutV0 : ApproxEq (branchOutput T outNum outDen a0 v0) val0 := by
        unfold branchOutput
        exact approxEq_trans (BallValue.mul_congr (approxEq_symm hOut0Eq) (approxEq_refl _))
          (approxEq_trans (BallValue.mul_assoc _ _ _) (ofGaussian_mul_inv_cancel (outDenDiv a0 hEp) val0))
      exact integral_tower_monodromy_fixes_root T hDeg outNum outDen p hpDist hEloop0
        v0 hV0 k0 (approxEq_trans hOutV0 hk0) perms

/-- Non-transitive topological obstruction theorem: if EVERY root index `k : Fin n` is moved by
some element of `Bijection.derivedAt (Action.generated perms) h` (no transitivity required — e.g.
reducible/multi-orbit actions whose orbits are all nonsolvable), then no valid evaluation of
`Phi : RadicalFormula n h` at `vietaCoeffs p` (avoiding `formulaExceptionalPoly Phi`) solves
`G_n(val0, vietaCoeffs p) = 0`. -/
theorem radical_obstruction_of_no_fixed_point {n h m : Nat} (Phi : RadicalFormula n h)
    (p : Fin n → Canonical) (hpDist : ∀ i j : Fin n, i ≠ j → p i ≠ p j)
    (hEp : (formulaExceptionalPoly Phi).eval (vietaCoeffs p) ≠ 0)
    (u0 : Fin h → BallValue) (val0 : BallValue)
    (hVal0 : Phi.tower.ValidIn ringEval.toEvalStructure (fun k => ofGaussian (vietaCoeffs p k)) u0)
    (hOut0 : Phi.output.EvalIn ringEval.toEvalStructure
      (combineEnv (fun k => ofGaussian (vietaCoeffs p k)) u0) val0)
    (hRoot0 : IsZero (evalGenericMonic ringEval (vietaCoeffs p) val0))
    (perms : Fin m → Bijection n n)
    (hNoFix : ∀ k : Fin n, ∃ perm,
      (Bijection.derivedAt (Action.generated perms) h).contains perm ∧ perm.forward k ≠ k) :
    False := by
  obtain ⟨k0, hk0⟩ := findMatchingVietaRoot p (minDistinctSep_pos p hpDist)
    (fun _ _ hNe => minDistinctSep_le p hNe) val0 hRoot0
  obtain ⟨perm, hMem, hMove⟩ := hNoFix k0
  exact hMove (radical_formula_monodromy_fixes_root Phi p hpDist hEp u0 val0 hVal0 hOut0 k0 hk0 perms hMem)

/-- General topological obstruction theorem: for any `RadicalFormula n h`, any distinct root tuple
`p : Fin n → Canonical` avoiding `formulaExceptionalPoly Phi`, any valid evaluation `(u0, val0)`
solving `G_n(val0, vietaCoeffs p) = 0`, and any finite permutation family `perms` generating a
transitive action on `Fin n` that is nonsolvable at derived depth `h`, we derive `False`. -/
theorem radical_obstruction_of_nonsolvable_monodromy {n h m : Nat} (Phi : RadicalFormula n h)
    (p : Fin n → Canonical) (hpDist : ∀ i j : Fin n, i ≠ j → p i ≠ p j)
    (hEp : (formulaExceptionalPoly Phi).eval (vietaCoeffs p) ≠ 0)
    (u0 : Fin h → BallValue) (val0 : BallValue)
    (hVal0 : Phi.tower.ValidIn ringEval.toEvalStructure (fun k => ofGaussian (vietaCoeffs p k)) u0)
    (hOut0 : Phi.output.EvalIn ringEval.toEvalStructure
      (combineEnv (fun k => ofGaussian (vietaCoeffs p k)) u0) val0)
    (hRoot0 : IsZero (evalGenericMonic ringEval (vietaCoeffs p) val0))
    (perms : Fin m → Bijection n n)
    (hTrans : ∀ i j : Fin n, ∃ perm, (Action.generated perms).contains perm ∧ perm.forward i = j)
    (hNonsolv : ¬ Action.Trivial (Bijection.derivedAt (Action.generated perms) h)) :
    False := by
  unfold formulaExceptionalPoly at hEp
  cases hElim : eliminateFormula Phi with
  | invalid Eelim _ hRefute =>
      rw [hElim] at hEp
      exact hRefute ringEval (vietaCoeffs p) u0 val0 hEp hVal0 hOut0
  | regular r T hDeg scales _ outNum outDen _ Eelim _ _ outDenDiv towerGapDiv resGapDiv sound =>
      rw [hElim] at hEp
      let a0 := vietaCoeffs p
      have hEloop0 : (towerLoopExceptionalPoly T outNum outDen).eval a0 ≠ 0 := by
        unfold towerLoopExceptionalPoly
        rw [basePoly_eval_mul, basePoly_eval_mul]
        exact mul_ne_zero_direct
          (mul_ne_zero_direct (towerGapDiv a0 hEp) (outDenDiv a0 hEp))
          (resGapDiv a0 hEp)
      obtain ⟨hV0, hOut0Eq⟩ := sound ringEval a0 u0 val0 hEp hVal0 hOut0
      let v0 : Fin h → BallValue := fun i => mul (ofGaussian ((scales i).eval a0)) (u0 i)
      have hOutV0 : ApproxEq (branchOutput T outNum outDen a0 v0) val0 := by
        unfold branchOutput
        exact approxEq_trans (BallValue.mul_congr (approxEq_symm hOut0Eq) (approxEq_refl _))
          (approxEq_trans (BallValue.mul_assoc _ _ _) (ofGaussian_mul_inv_cancel (outDenDiv a0 hEp) val0))
      obtain ⟨k0, hk0⟩ := findMatchingVietaRoot p (minDistinctSep_pos p hpDist)
        (fun _ _ hNe => minDistinctSep_le p hNe) val0 hRoot0
      exact hNonsolv (integral_tower_monodromy_trivial_of_transitive T hDeg outNum outDen p hpDist hEloop0
        v0 hV0 k0 (approxEq_trans hOutV0 hk0) perms (hTrans k0))

/-! ## Pointwise, quantitative-apartness, Zariski-open, and local-ball Abel–Ruffini theorems -/

private theorem quarter_normSq_lower_of_diff {u v : Canonical} (hDiff : normSq (v - u) < normSq u / 4) :
    normSq u / 4 ≤ normSq v := by
  have hTri : normSq u ≤ 2 * (normSq v + normSq (u - v)) := by
    have h := normSq_add_le_two v (u - v)
    have hSplit : v + (u - v) = u := by ring1
    rwa [hSplit] at h
  have hSubComm : normSq (u - v) = normSq (v - u) := normSq_sub_comm u v
  rw [hSubComm] at hTri
  have hLe1 : normSq u ≤ 2 * normSq v + normSq u / 2 := by
    have hHalf : 2 * (normSq u / 4) = normSq u / 2 := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      have hC : (2 : Rational) * (4 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide +kernel
      calc 2 * (normSq u * (4 : Rational)⁻¹) = (2 * (4 : Rational)⁻¹) * normSq u := by ring1
      _ = (2 : Rational)⁻¹ * normSq u := by rw [hC]
      _ = normSq u * (2 : Rational)⁻¹ := by ring1
    calc normSq u ≤ 2 * (normSq v + normSq (v - u)) := hTri
    _ ≤ 2 * (normSq v + normSq u / 4) :=
          mul_le_mul_of_nonneg_left_direct (add_le_add_direct (le_refl _) hDiff.le) (by decide +kernel)
    _ = 2 * normSq v + 2 * (normSq u / 4) := by ring1
    _ = 2 * normSq v + normSq u / 2 := by rw [hHalf]
  have hHalfLe : normSq u / 2 ≤ 2 * normSq v := by
    apply le_of_sub_nonneg_direct
    have hId : 2 * normSq v - normSq u / 2 = (2 * normSq v + normSq u / 2) - normSq u := by
      rw [div_eq_mul_inv_direct]
      have hC : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide +kernel
      calc 2 * normSq v - normSq u * (2 : Rational)⁻¹
          = 2 * normSq v + normSq u * (2 : Rational)⁻¹ - normSq u * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) := by ring1
      _ = 2 * normSq v + normSq u * (2 : Rational)⁻¹ - normSq u * 1 := by rw [hC]
      _ = 2 * normSq v + normSq u * (2 : Rational)⁻¹ - normSq u := by ring1
    rw [hId]; exact sub_nonneg_direct hLe1
  have hMul := mul_le_mul_of_nonneg_left_direct hHalfLe (by decide +kernel : (0 : Rational) ≤ (2 : Rational)⁻¹)
  have hL : (2 : Rational)⁻¹ * (normSq u / 2) = normSq u / 4 := by
    rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
    have hC : (2 : Rational)⁻¹ * (2 : Rational)⁻¹ = (4 : Rational)⁻¹ := by decide +kernel
    calc (2 : Rational)⁻¹ * (normSq u * (2 : Rational)⁻¹) = ((2 : Rational)⁻¹ * (2 : Rational)⁻¹) * normSq u := by ring1
    _ = (4 : Rational)⁻¹ * normSq u := by rw [hC]
    _ = normSq u * (4 : Rational)⁻¹ := by ring1
  have hR : (2 : Rational)⁻¹ * (2 * normSq v) = normSq v := by
    have hC : (2 : Rational)⁻¹ * 2 = 1 := by decide +kernel
    calc (2 : Rational)⁻¹ * (2 * normSq v) = ((2 : Rational)⁻¹ * 2) * normSq v := by ring1
    _ = 1 * normSq v := by rw [hC]
    _ = normSq v := by ring1
  rwa [hL, hR] at hMul

/-- **Pointwise Topological Abel–Ruffini Theorem**: uniformly for every degree `n ≥ 5`, every
height `h`, every `Phi : RadicalFormula n h`, and EVERY Gaussian-rational coefficient point
`a : Fin n → Canonical` avoiding `formulaExceptionalPoly Phi` (with no open-ball or distinct-root
assumption), no valid `BallValue` evaluation of `Phi` at `a` solves `G_n(z, a) = 0`. -/
theorem topological_abel_ruffini_pointwise {n h : Nat} (hn : 5 ≤ n) (Phi : RadicalFormula n h)
    (a : Fin n → Canonical) (ha : (formulaExceptionalPoly Phi).eval a ≠ 0)
    (u : Fin h → BallValue) (val : BallValue)
    (hVal : Phi.tower.ValidIn ringEval.toEvalStructure (fun k => ofGaussian (a k)) u)
    (hOut : Phi.output.EvalIn ringEval.toEvalStructure
      (combineEnv (fun k => ofGaussian (a k)) u) val) :
    ¬ IsZero (evalGenericMonic ringEval a val) := by
  intro hRoot
  unfold formulaExceptionalPoly at ha
  cases hElim : eliminateFormula Phi with
  | invalid Eelim _ hRefute =>
      rw [hElim] at ha
      exact hRefute ringEval a u val ha hVal hOut
  | regular r T hDeg scales _ outNum outDen _ Eelim _ _ outDenDiv towerGapDiv resGapDiv sound =>
      rw [hElim] at ha
      let resElem := monicResidualElem T outNum outDen
      let resDecomp := lowestTermDecomp (charPoly (mulMat T resElem)) (charPoly_terms_ne_nil _ basePoly_one_ne_zero)
      let Eloop : BasePoly n := (integralTowerGapPoly T * outDen) * resDecomp.coeff
      have hEloopA : Eloop.eval a ≠ 0 := by
        change ((integralTowerGapPoly T * outDen) * resDecomp.coeff).eval a ≠ 0
        rw [basePoly_eval_mul, basePoly_eval_mul]
        exact mul_ne_zero_direct
          (mul_ne_zero_direct (towerGapDiv a ha) (outDenDiv a ha))
          (resGapDiv a ha)
      have hEloopNz : Eloop ≠ 0 := fun hZ => by
        rw [hZ] at hEloopA; exact hEloopA (Sparse.eval_zero a)
      obtain ⟨hV, hOutEq⟩ := sound ringEval a u val ha hVal hOut
      let v : Fin h → BallValue := fun i => mul (ofGaussian ((scales i).eval a)) (u i)
      have hResZ : IsZero (evalAlg ringEval T a v resElem) :=
        approxEq_trans (evalAlg_monicResidualElem ringEval T a v hV outNum outDen val hOutEq)
          (approxEq_trans (BallValue.mul_congr (approxEq_refl _) hRoot) (ringEval.mul_zero _))
      -- Choose a small ball around `a` where `stepTower` preserves `IsZero (evalAlg resElem)`
      let aMax := finMaxRat fun j => normSq (a j)
      have haMax1 : 1 ≤ aMax := one_le_finMaxRat _
      let aBound : Rational := 2 * aMax + 1
      have hAB : 1 ≤ aBound := by
        have hNN : 0 ≤ 2 * aMax := mul_nonneg_direct (by decide +kernel) (rat_nonneg_of_one_le haMax1)
        calc (1 : Rational) = 0 + 1 := by ring1
        _ ≤ 2 * aMax + 1 := add_le_add_direct hNN (le_refl _)
      have haB : ∀ j : Fin n, normSq (a j) ≤ aBound := fun j => by
        have hLe := le_finMaxRat (fun k => normSq (a k)) j
        have h2Le : aMax ≤ 2 * aMax := by
          calc aMax = 1 * aMax := by ring1
          _ ≤ 2 * aMax := mul_le_mul_of_nonneg_right_direct (by decide +kernel) (rat_nonneg_of_one_le haMax1)
        calc normSq (a j) ≤ aMax := hLe
        _ ≤ 2 * aMax := h2Le
        _ = 2 * aMax + 0 := by ring1
        _ ≤ 2 * aMax + 1 := add_le_add_direct (le_refl _) (by decide +kernel)
      have hEA_pos : 0 < normSq (Eloop.eval a) := normSq_pos hEloopA
      let excLoopMin : Rational := normSq (Eloop.eval a) / 4
      have hExcPos : 0 < excLoopMin := div_pos_direct hEA_pos (by decide +kernel)
      let rE := evalBallRadius Eloop a excLoopMin
      have hrEPos : 0 < rE := evalBallRadius_pos Eloop a hExcPos
      let left2Min : Rational := excLoopMin / (normSqBound resDecomp.coeff aBound + 1)
      have hLeft2Pos : 0 < left2Min :=
        div_pos_direct hExcPos (lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (by
          calc (1 : Rational) = 0 + 1 := by ring1
          _ ≤ normSqBound resDecomp.coeff aBound + 1 :=
            add_le_add_direct (normSqBound_nonneg _ (rat_nonneg_of_one_le hAB)) (le_refl _)))
      let towerExcMin : Rational := left2Min / (normSqBound outDen aBound + 1)
      have hTExcPos : 0 < towerExcMin :=
        div_pos_direct hLeft2Pos (lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (by
          calc (1 : Rational) = 0 + 1 := by ring1
          _ ≤ normSqBound outDen aBound + 1 :=
            add_le_add_direct (normSqBound_nonneg _ (rat_nonneg_of_one_le hAB)) (le_refl _)))
      let resCMin : Rational := excLoopMin / (normSqBound (integralTowerGapPoly T * outDen) aBound + 1)
      have hResCMinPos : 0 < resCMin :=
        div_pos_direct hExcPos (lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (by
          calc (1 : Rational) = 0 + 1 := by ring1
          _ ≤ normSqBound (integralTowerGapPoly T * outDen) aBound + 1 :=
            add_le_add_direct (normSqBound_nonneg _ (rat_nonneg_of_one_le hAB)) (le_refl _)))
      let resGap := elemGap T resElem aBound resCMin
      have hResGapPos : 0 < resGap := elemGap_pos T resElem aBound hResCMinPos
      let dvOut : Rational := resGap / (4 * algElemLipV T resElem aBound)
      have hDvPos : 0 < dvOut := div_pos_direct hResGapPos
        (mul_pos_direct (by decide +kernel) (rat_pos_of_one_le (one_le_algElemLipV T resElem aBound)))
      let coeffCap : Rational := min (stepReq T aBound towerExcMin dvOut)
        (resGap / (4 * algElemLipA T resElem aBound))
      have hCCPos : 0 < coeffCap := Basic.lt_min (stepReq_pos T hDeg hAB hTExcPos hDvPos)
        (div_pos_direct hResGapPos
          (mul_pos_direct (by decide +kernel) (rat_pos_of_one_le (one_le_algElemLipA T resElem aBound))))
      let rad : Rational := min (min (1 / 4) rE) coeffCap
      have hRadPos : 0 < rad := Basic.lt_min (Basic.lt_min (by decide +kernel) hrEPos) hCCPos
      -- Perturb in one step to a nearby distinct Gaussian-rational root tuple `p` avoiding `Eloop`
      obtain ⟨p, hpDist, hEloopP, hNear⟩ := regular_vieta_point_in_ball Eloop hEloopNz a hRadPos
      let a' := vietaCoeffs p
      have ha'B : ∀ j : Fin n, normSq (a' j) ≤ aBound := fun j => by
        have hSplit : a' j = a j + (a' j - a j) := by ring1
        have hDLe : normSq (a' j - a j) ≤ 1 / 4 :=
          (hNear j).le.trans ((Basic.min_le_left _ _).trans (Basic.min_le_left _ _))
        have h24 : 2 * (1 / 4 : Rational) ≤ 1 := by decide +kernel
        rw [hSplit]
        calc normSq (a j + (a' j - a j)) ≤ 2 * (normSq (a j) + normSq (a' j - a j)) := normSq_add_le_two _ _
        _ ≤ 2 * (aMax + 1 / 4) :=
              mul_le_mul_of_nonneg_left_direct
                (add_le_add_direct (le_finMaxRat (fun k => normSq (a k)) j) hDLe) (by decide +kernel)
        _ = 2 * aMax + 2 * (1 / 4) := by ring1
        _ ≤ 2 * aMax + 1 := add_le_add_direct (le_refl _) h24
      have hEL_a : excLoopMin ≤ normSq (Eloop.eval a) := by
        change normSq (Eloop.eval a) / 4 ≤ normSq (Eloop.eval a)
        rw [div_eq_mul_inv_direct]
        calc normSq (Eloop.eval a) * (4 : Rational)⁻¹ ≤ normSq (Eloop.eval a) * 1 :=
              mul_le_mul_of_nonneg_left_direct (by decide +kernel) hEA_pos.le
        _ = normSq (Eloop.eval a) := by ring1
      have hEL_a' : excLoopMin ≤ normSq (Eloop.eval a') :=
        quarter_normSq_lower_of_diff (normSq_eval_sub_lt_of_ballRadius Eloop a hExcPos a'
          (fun j => (hNear j).le.trans ((Basic.min_le_left _ _).trans (Basic.min_le_right _ _))))
      have hTGapA : towerExcMin ≤ normSq ((integralTowerGapPoly T).eval a) :=
        normSq_factor_left_ge (integralTowerGapPoly T) outDen hAB a haB
          (normSq_factor_left_ge (integralTowerGapPoly T * outDen) resDecomp.coeff hAB a haB hEL_a)
      have hTGapP : towerExcMin ≤ normSq ((integralTowerGapPoly T).eval a') :=
        normSq_factor_left_ge (integralTowerGapPoly T) outDen hAB a' ha'B
          (normSq_factor_left_ge (integralTowerGapPoly T * outDen) resDecomp.coeff hAB a' ha'B hEL_a')
      have hResCP : resCMin ≤ normSq (resDecomp.coeff.eval a') :=
        normSq_factor_right_ge (integralTowerGapPoly T * outDen) resDecomp.coeff hAB a' ha'B hEL_a'
      have hAStepReq : ∀ j, normSq (a' j - a j) ≤ stepReq T aBound towerExcMin dvOut := fun j =>
        (hNear j).le.trans ((Basic.min_le_right _ _).trans (Basic.min_le_left _ _))
      have hAStepCap : ∀ j, normSq (a' j - a j) ≤ coeffCap := fun j =>
        (hNear j).le.trans (Basic.min_le_right _ _)
      let s := stepTower T hDeg hAB hTExcPos hDvPos a a' haB ha'B hTGapA hTGapP hAStepReq v hV
      have hResZP : IsZero (evalAlg ringEval T a' s.val resElem) := by
        have hDiff := evalAlg_sub_normSqLe T resElem hAB hCCPos.le hDvPos.le a a' haB ha'B hAStepCap
          v s.val hV s.property.1 (fun i => BallValue.NormSqLe.mono (s.property.2 i) (Basic.min_le_left _ _))
        have hHalf := BallValue.NormSqLe.mono hDiff
          (res_step_lt_gap hResGapPos (one_le_algElemLipA T resElem aBound) (one_le_algElemLipV T resElem aBound)
            (Basic.min_le_right _ _) (le_refl _))
        apply isZero_of_not_not; intro hNz
        have hGe := algElem_dichotomy T resElem hAB hResCMinPos a' ha'B hResCP s.val s.property.1 hNz
        have hLe : NormSqLe (evalAlg ringEval T a' s.val resElem) (resGap / 2) :=
          BallValue.NormSqLe.congr
            (approxEq_trans (BallValue.sub_congr (approxEq_refl _) hResZ) (BallValue.sub_zero _)) hHalf
        exact false_of_normSqLe_and_normSqGe (half_lt_self hResGapPos) hLe hGe
      have hOutDenP : outDen.eval a' ≠ 0 := eval_ne_zero_right_of_mul (eval_ne_zero_left_of_mul hEloopP)
      have hMonicP := isZero_evalGenericMonic_of_res_zero T outNum outDen a' s.val s.property.1 hOutDenP hResZP
      obtain ⟨k0, hk0⟩ := findMatchingVietaRoot p (minDistinctSep_pos p hpDist)
        (fun _ _ hNe => minDistinctSep_le p hNe) (branchOutput T outNum outDen a' s.val) hMonicP
      cases n with
      | zero => exact False.elim (Nat.not_succ_le_zero 4 hn)
      | succ edges =>
          let perms : Fin edges → Bijection (edges + 1) (edges + 1) :=
            fun edge => transposition edge.castSucc edge.succ
          have hTrans : ∀ k : Fin (edges + 1),
              ∃ perm, (Action.generated perms).contains perm ∧ perm.forward k0 = k := fun k =>
            ⟨transposition k0 k, adjacent_monodromy_full edges (transposition k0 k),
              (transposition_forward k0 k k0).trans (swapIndices_left k0 k)⟩
          exact adjacent_monodromy_nonsolvable hn h
            (integral_tower_monodromy_trivial_of_transitive T hDeg outNum outDen p hpDist hEloopP
              s.val s.property.1 k0 hk0 perms hTrans)

/-- Natural power of a positive rational is positive. -/
theorem rat_pow_pos {x : Rational} (hx : 0 < x) : (k : Nat) → 0 < x ^ k
  | 0 => by rw [pow_zero]; decide +kernel
  | k + 1 => by rw [pow_succ]; exact mul_pos_direct (rat_pow_pos hx k) hx

/-- Squared-norm upper bound for `(ofGaussian c) ^ k`. -/
theorem normSqLe_pow_ofGaussian (c : Canonical) : (k : Nat) →
    NormSqLe (pow (ofGaussian c) k) (normSq c ^ k)
  | 0 => by rw [pow_zero]; exact BallValue.NormSqLe.one
  | k + 1 => by
      rw [pow_succ]
      have hPowNN : 0 ≤ normSq c ^ k := by
        induction k with
        | zero => rw [pow_zero]; decide +kernel
        | succ m ih => rw [pow_succ]; exact mul_nonneg_direct ih (normSq_nonneg c)
      exact BallValue.NormSqLe.mul hPowNN (normSq_nonneg c)
        (normSqLe_pow_ofGaussian c k) (normSqLe_ofGaussian c)

/-- **Quantitative Apartness Topological Abel–Ruffini Theorem**: uniformly for every degree
`n ≥ 5`, every height `h`, every `Phi : RadicalFormula n h`, and EVERY Gaussian-rational
coefficient point `a : Fin n → Canonical` avoiding `formulaExceptionalPoly Phi`, constructively
compute an explicit positive rational margin `eta > 0` (independent of branch choice) such that
`|G_n(val, a)|² ≥ eta` for EVERY valid `BallValue` evaluation `(u, val)` of `Phi` at `a`. -/
def topological_abel_ruffini_apartness {n h : Nat} (hn : 5 ≤ n) (Phi : RadicalFormula n h)
    (a : Fin n → Canonical) (ha : (formulaExceptionalPoly Phi).eval a ≠ 0) :
    { eta : Rational // 0 < eta ∧
        ∀ (u : Fin h → BallValue) (val : BallValue),
          Phi.tower.ValidIn ringEval.toEvalStructure (fun k => ofGaussian (a k)) u →
          Phi.output.EvalIn ringEval.toEvalStructure
            (combineEnv (fun k => ofGaussian (a k)) u) val →
          NormSqGe (evalGenericMonic ringEval a val) eta } := by
  cases hElim : eliminateFormula Phi with
  | invalid Eelim _ hRefute =>
      refine ⟨1, by decide +kernel, fun u val hVal hOut => ?_⟩
      unfold formulaExceptionalPoly at ha
      rw [hElim] at ha
      exact False.elim (hRefute ringEval a u val ha hVal hOut)
  | regular r T hDeg scales _ outNum outDen _ Eelim _ _ outDenDiv _ resGapDiv sound =>
      have haE : Eelim.eval a ≠ 0 := by
        unfold formulaExceptionalPoly at ha; rwa [hElim] at ha
      let resElem := monicResidualElem T outNum outDen
      let resDecomp := lowestTermDecomp (charPoly (mulMat T resElem)) (charPoly_terms_ne_nil _ basePoly_one_ne_zero)
      let aBound := finMaxRat fun j => normSq (a j)
      have hAB : 1 ≤ aBound := one_le_finMaxRat _
      let resCMin := normSq (resDecomp.coeff.eval a)
      have hResCMinPos : 0 < resCMin := normSq_pos (resGapDiv a haE)
      let gap := elemGap T resElem aBound resCMin
      have hGapPos : 0 < gap := elemGap_pos T resElem aBound hResCMinPos
      let denPow := normSq (outDen.eval a) ^ n
      have hDenPowPos : 0 < denPow := rat_pow_pos (normSq_pos (outDenDiv a haE)) n
      refine ⟨gap / denPow, div_pos_direct hGapPos hDenPowPos, fun u val hVal hOut => ?_⟩
      have hNotRoot := topological_abel_ruffini_pointwise hn Phi a ha u val hVal hOut
      obtain ⟨hV, hOutEq⟩ := sound ringEval a u val haE hVal hOut
      let v : Fin h → BallValue := fun i => mul (ofGaussian ((scales i).eval a)) (u i)
      have hResEq := evalAlg_monicResidualElem ringEval T a v hV outNum outDen val hOutEq
      have hResNz : ¬ IsZero (evalAlg ringEval T a v resElem) := fun hResZ => by
        have hProdZ : IsZero (mul (pow (ofGaussian (outDen.eval a)) n) (evalGenericMonic ringEval a val)) :=
          approxEq_trans (approxEq_symm hResEq) hResZ
        have hDenPowNz : ¬ IsZero (pow (ofGaussian (outDen.eval a)) n) := fun hZ =>
          BallValue.ofGaussian_ne_zero (outDenDiv a haE) (ringEval.isZero_of_pow_zero hZ)
        exact hNotRoot (zero_of_mul_zero_of_ne_zero hDenPowNz hProdZ)
      have hResGe : NormSqGe (evalAlg ringEval T a v resElem) gap :=
        algElem_dichotomy T resElem hAB hResCMinPos a (fun j => le_finMaxRat (fun k => normSq (a k)) j)
          (le_refl _) v hV hResNz
      have hProdGe : NormSqGe (mul (evalGenericMonic ringEval a val) (pow (ofGaussian (outDen.eval a)) n)) gap :=
        BallValue.NormSqGe.congr (approxEq_trans hResEq (BallValue.mul_comm _ _)) hResGe
      exact normSqGe_of_mul_normSqLe hGapPos hDenPowPos hProdGe (normSqLe_pow_ofGaussian (outDen.eval a) n)

/-- **Zariski-open Topological Abel–Ruffini Theorem**: for every `n ≥ 5` and every `Phi : RadicalFormula n h`,
there is NO nonzero exceptional locus `E : BasePoly n` outside which `Phi` solves `G_n(z, a) = 0`. -/
theorem no_zariski_root_branch {n h : Nat} (hn : 5 ≤ n) (Phi : RadicalFormula n h) :
    ¬ ∃ E : BasePoly n, E ≠ 0 ∧
      ∀ a : Fin n → Canonical, E.eval a ≠ 0 →
        ∃ (u : Fin h → BallValue) (val : BallValue),
          Phi.tower.ValidIn ringEval.toEvalStructure (fun k => ofGaussian (a k)) u ∧
          Phi.output.EvalIn ringEval.toEvalStructure (combineEnv (fun k => ofGaussian (a k)) u) val ∧
          IsZero (evalGenericMonic ringEval a val) := by
  rintro ⟨Euser, hEuserNz, hRep⟩
  let Ecomb := Euser * formulaExceptionalPoly Phi
  have hEcombNz : Ecomb ≠ 0 := basePoly_mul_ne_zero hEuserNz (formulaExceptionalPoly_ne_zero Phi)
  let pt := avoidBoxes Ecomb (terms_ne_nil_of_ne_zero hEcombNz)
    (fun _ => Box.unit) (fun _ => ⟨by decide, by decide⟩)
  obtain ⟨u, val, hVal, hOut, hRoot⟩ := hRep pt.val (eval_ne_zero_left_of_mul pt.property.2)
  exact topological_abel_ruffini_pointwise hn Phi pt.val (eval_ne_zero_right_of_mul pt.property.2)
    u val hVal hOut hRoot

/-- A finite radical formula `Phi : RadicalFormula n h` represents a local root branch of the
generic degree-`n` monic polynomial `G_n(z, a) = z^n + ∑_{k < n} a_k z^k` on the open ball
`B(center, radius)` if there exists some nonzero exceptional locus `E : BasePoly n` such that
at every Gaussian-rational point `a` inside the ball with `E.eval a ≠ 0`, `Phi` has a valid
`BallValue` evaluation solving `G_n(z, a) = 0`. -/
@[expose] def RepresentsLocalRootBranch {n h : Nat} (Phi : RadicalFormula n h)
    (center : Fin n → Canonical) (radius : Rational) : Prop :=
  ∃ E : BasePoly n, E ≠ 0 ∧
    ∀ a : Fin n → Canonical, (∀ j : Fin n, normSq (a j - center j) < radius) → E.eval a ≠ 0 →
      ∃ (u : Fin h → BallValue) (val : BallValue),
        Phi.tower.ValidIn ringEval.toEvalStructure (fun k => ofGaussian (a k)) u ∧
        Phi.output.EvalIn ringEval.toEvalStructure (combineEnv (fun k => ofGaussian (a k)) u) val ∧
        IsZero (evalGenericMonic ringEval a val)

/-- **Constructive Topological Abel–Ruffini Theorem**: uniformly for every degree `n ≥ 5`, every
finite radical tower height `h`, every finite radical formula `Phi : RadicalFormula n h`, every
basepoint `center : Fin n → Canonical`, and every `radius > 0`, `Phi` does not represent a local
root branch of the generic degree-`n` polynomial `G_n(z, a)` on `B(center, radius)`. -/
theorem topological_abel_ruffini {n h : Nat} (hn : 5 ≤ n) (Phi : RadicalFormula n h)
    (center : Fin n → Canonical) {radius : Rational} (hRad : 0 < radius) :
    ¬ RepresentsLocalRootBranch Phi center radius := by
  rintro ⟨Euser, hEuserNz, hRep⟩
  let Ecomb := Euser * formulaExceptionalPoly Phi
  have hEcombNz : Ecomb ≠ 0 := basePoly_mul_ne_zero hEuserNz (formulaExceptionalPoly_ne_zero Phi)
  let s := sideForRadius radius
  have hs : 0 < s := sideForRadius_pos hRad
  let pt := avoidBoxes Ecomb (terms_ne_nil_of_ne_zero hEcombNz)
    (fun j => squareBox (center j) hs) (fun j => squareBox_proper (center j) hs)
  have hNear : ∀ j : Fin n, normSq (pt.val j - center j) < radius := fun j =>
    lt_of_lt_of_le (normSq_sub_lt_of_squareBox hs (pt.property.1 j)) (two_mul_sideForRadius_sq_le hRad)
  obtain ⟨u, val, hVal, hOut, hRoot⟩ := hRep pt.val hNear (eval_ne_zero_left_of_mul pt.property.2)
  exact topological_abel_ruffini_pointwise hn Phi pt.val (eval_ne_zero_right_of_mul pt.property.2)
    u val hVal hOut hRoot

/-- **Quintic Unsolvability by Radicals**: no finite radical formula of any tower height `h`
represents a local root branch of the generic quintic `z^5 + a_4 z^4 + ... + a_0` on any
nonempty open ball `B(center, radius)`. -/
theorem quintic_unsolvable_by_radicals {h : Nat} (Phi : RadicalFormula 5 h)
    (center : Fin 5 → Canonical) {radius : Rational} (hRad : 0 < radius) :
    ¬ RepresentsLocalRootBranch Phi center radius :=
  topological_abel_ruffini (Nat.le_refl 5) Phi center hRad

end Purelib.Algebra.Radical.AbelRuffini

