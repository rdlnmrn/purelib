module

public import Purelib.Data.Function.Iterate
public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Data.Rat.Interval.Width
public import Purelib.Dynamics.Interval.Entropy.PrimitiveWords
public import Purelib.Dynamics.Interval.Sharkovsky.Order
public import Purelib.Dynamics.Rational.BracketCycle
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Rounding.Floor
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Piecewise-affine rational dynamics with exact `x ∈ ℚ` periodic orbits (Route B)

For continuous piecewise-affine maps `f : ℚ → ℚ` on a finite rational grid
`x₀ < x₁ < … < x_m`, every Markov-admissible walk `w = (i₀, …, i_n)` defines an
exact affine branch `x ↦ α_w x + β_w` (`α_w, β_w ∈ ℚ`) mapping an explicit closed
rational subinterval `J_w ⊆ [x_{i₀}, x_{i₀+1}]` bijectively onto
`[x_{i_n}, x_{i_n+1}]`. Whenever `α_w ≠ 1`, the exact fraction
`x_w = β_w / (1 - α_w) ∈ ℚ` lies in `J_w` and satisfies `f^[n](x_w) = x_w` as an
exact equality in `ℚ` with exact rational multiplier `α_w ∈ ℚ`.

This bypasses Morton's nonlinear obstruction over `ℚ` and yields:
1. Exact-`ℚ` Period-Three and Sharkovsky theorems for rational connect-the-dots
   maps (`connectThreeCycle`),
2. Literal-`ℚ` `fib (k + 2)` separated entropy families and finite-horizon
   Li–Yorke pairs on expanding two-piece horseshoes,
3. Executable concrete examples (`tentMap`, `threeCycleMap`, and `sawtoothMap`)
   with exact rational periodic orbits of periods `1, 2, 3, 4, 5, 6, 7`.
-/

public section

namespace Purelib.Dynamics.Rational.PiecewiseAffine

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Function (iterateMap iterateMap_add)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Dynamics.Interval.Entropy
  (fib fibWords fibWords_length fibWords_word_length fibWords_noAdjA fibWords_distinct
   noAdjA)
open Purelib.Dynamics.Interval.Sharkovsky (SharkovskyGe)
open Purelib.Dynamics.Rational.BracketCycle
  (absDiff absDiff_comm absDiff_nonneg absDiff_le_width bisectionDepth sub_le_absDiff)

/-! ### Rational algebra helpers -/

private theorem pos_of_sharkovskyGe {m n : Nat} (h : SharkovskyGe m n) : 0 < n := by
  rcases h with ⟨hm, rfl⟩ | ⟨_, hn, _⟩
  · exact hm
  · exact hn

private theorem mul_div_cancel_rat {a b : Rational} (hb : b ≠ 0) : b * (a / b) = a := by
  have h : b * (a / b) = (a / b) * b := by ring1
  rw [h]; exact Fraction.Field.div_mul_cancel_of_ne _ _ hb

private theorem mul_div_cancel_right_rat {a b : Rational} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [ExplicitField.div_eq_mul_inv]
  calc
    a * b * b⁻¹ = a * (b * b⁻¹) := by ring1
    _ = a * 1 := by rw [ExplicitField.mul_inv_cancel b hb]
    _ = a := by ring1

private theorem neg_pos_of_neg {x : Rational} (hx : x < 0) : 0 < -x := by
  have h := Arithmetic.neg_lt_neg_direct hx
  have hl : -(0 : Rational) = 0 := by ring1
  rw [hl] at h; exact h

private theorem absDiff_mul_eq {s u v : Rational} (hs : 0 ≤ s) :
    absDiff (s * u) (s * v) = s * absDiff u v := by
  unfold absDiff
  by_cases huv : u ≤ v
  · have hsuv : s * u ≤ s * v := Arithmetic.mul_le_mul_of_nonneg_left_direct huv hs
    rw [ite_eq_left hsuv, ite_eq_left huv]; ring1
  · have hvu : v ≤ u := (lt_of_not_ge huv).le
    by_cases hsuv : s * u ≤ s * v
    · have hsvu : s * v ≤ s * u := Arithmetic.mul_le_mul_of_nonneg_left_direct hvu hs
      have heq : s * u = s * v := Basic.le_antisymm _ _ hsuv hsvu
      rw [ite_eq_left hsuv, ite_eq_right huv]
      have h1 : s * (u - v) = s * u - s * v := by ring1
      rw [h1, heq]
    · rw [ite_eq_right hsuv, ite_eq_right huv]; ring1

private theorem absDiff_neg_mul_eq {s u v : Rational} (hs : s ≤ 0) :
    absDiff (s * u) (s * v) = (-s) * absDiff u v := by
  have hns : 0 ≤ -s := by
    have h := Arithmetic.neg_le_neg_direct hs
    have hl : -(0 : Rational) = 0 := by ring1
    rw [hl] at h; exact h
  have hcomm : absDiff (s * u) (s * v) = absDiff ((-s) * v) ((-s) * u) := by
    unfold absDiff
    by_cases h1 : s * u ≤ s * v
    · have h2 : (-s) * v ≤ (-s) * u := by
        have hn := Arithmetic.neg_le_neg_direct h1
        have ha : -(s * v) = (-s) * v := by ring1
        have hb : -(s * u) = (-s) * u := by ring1
        rw [ha, hb] at hn; exact hn
      rw [ite_eq_left h1, ite_eq_left h2]; ring1
    · have h2 : ¬ ((-s) * v ≤ (-s) * u) := by
        intro hle
        apply h1
        have hn := Arithmetic.neg_le_neg_direct hle
        have ha : -((-s) * u) = s * u := by ring1
        have hb : -((-s) * v) = s * v := by ring1
        rw [ha, hb] at hn; exact hn
      rw [ite_eq_right h1, ite_eq_right h2]; ring1
  rw [hcomm, absDiff_mul_eq hns, absDiff_comm]

private theorem absDiff_add_right (u v b : Rational) :
    absDiff (u + b) (v + b) = absDiff u v := by
  unfold absDiff
  by_cases huv : u ≤ v
  · have h1 := Arithmetic.add_le_add_right_direct huv b
    rw [ite_eq_left h1, ite_eq_left huv]; ring1
  · have h1 : ¬ (u + b ≤ v + b) := by
      intro hle
      apply huv
      have h2 := Arithmetic.add_le_add_right_direct hle (-b)
      have ha : u + b + -b = u := by ring1
      have hb : v + b + -b = v := by ring1
      rw [ha, hb] at h2; exact h2
    rw [ite_eq_right h1, ite_eq_right huv]; ring1

/-! ### Piecewise-affine maps over `ℚ` -/

set_option genInjectivity false in
/-- A continuous piecewise-affine map `f : ℚ → ℚ` specified by `m ≥ 1` pieces on a
strictly increasing rational grid `grid 0 < grid 1 < … < grid m` and vertex values
`val 0, …, val m ∈ ℚ`. -/
structure PiecewiseMap where
  /-- Number of affine pieces (`m ≥ 1`). -/
  m : Nat
  /-- Positivity of `m`. -/
  mPos : 0 < m
  /-- Sorted rational grid points `x₀ < x₁ < … < x_m`. -/
  grid : Fin (m + 1) → Rational
  /-- Strict grid ordering. -/
  gridStrict : ∀ i : Fin m, grid i.castSucc < grid i.succ
  /-- Rational vertex values `y₀, …, y_m`. -/
  val : Fin (m + 1) → Rational

constructive_injectivity PiecewiseMap

namespace PiecewiseMap

/-- Closed interval `[grid i, grid (i + 1)]` of piece `i`. -/
@[expose] def pieceBounds (f : PiecewiseMap) (i : Fin f.m) : Interval.Bounds :=
  ⟨f.grid i.castSucc, f.grid i.succ, (f.gridStrict i).le⟩

/-- Domain hull `[grid 0, grid m]`. -/
@[expose] def domain (f : PiecewiseMap) : Interval.Bounds :=
  ⟨f.grid ⟨0, Nat.zero_lt_succ f.m⟩, f.grid ⟨f.m, Nat.lt_succ_self f.m⟩, by
    have hstep : ∀ d : Nat, (hd : d < f.m + 1) →
        f.grid ⟨0, Nat.zero_lt_succ f.m⟩ ≤ f.grid ⟨d, hd⟩ := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
          intro hd
          have h1 := ih (by omega0)
          have h2 := (f.gridStrict ⟨d, by omega0⟩).le
          exact h1.trans h2
    exact hstep f.m (Nat.lt_succ_self f.m)⟩

/-- Grid monotonicity: `j ≤ k → f.grid j ≤ f.grid k`. -/
theorem grid_mono (f : PiecewiseMap) {j k : Fin (f.m + 1)} (h : j.val ≤ k.val) :
    f.grid j ≤ f.grid k := by
  have hstep : ∀ d : Nat, (hd : j.val + d < f.m + 1) →
      f.grid j ≤ f.grid ⟨j.val + d, hd⟩ := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
        intro hd
        have h1 := ih (by omega0)
        have h2 := (f.gridStrict ⟨j.val + d, by omega0⟩).le
        exact h1.trans h2
  have heq : j.val + (k.val - j.val) = k.val := Nat.add_sub_of_le h
  have hres := hstep (k.val - j.val) (heq.symm ▸ k.isLt)
  have hfin : (⟨j.val + (k.val - j.val), heq.symm ▸ k.isLt⟩ : Fin (f.m + 1)) = k := Fin.ext heq
  rw [hfin] at hres; exact hres

/-- Strict grid monotonicity: `j < k → f.grid j < f.grid k`. -/
theorem grid_strictMono (f : PiecewiseMap) {j k : Fin (f.m + 1)} (h : j.val < k.val) :
    f.grid j < f.grid k := by
  have hj1 : j.val < f.m := by have := k.isLt; omega0
  have h1 : f.grid j < f.grid ⟨j.val + 1, by omega0⟩ := f.gridStrict ⟨j.val, hj1⟩
  have h2 : f.grid ⟨j.val + 1, by omega0⟩ ≤ f.grid k := f.grid_mono (show j.val + 1 ≤ k.val by omega0)
  exact lt_of_lt_of_le h1 h2

/-- Every piece refines the overall domain. -/
theorem pieceBounds_refines_domain (f : PiecewiseMap) (i : Fin f.m) :
    (f.pieceBounds i).Refines f.domain :=
  ⟨f.grid_mono (Nat.zero_le i.val), f.grid_mono (show i.val + 1 ≤ f.m by have := i.isLt; omega0)⟩

/-- Width of piece `i` is strictly positive. -/
theorem pieceWidth_pos (f : PiecewiseMap) (i : Fin f.m) :
    0 < f.grid i.succ - f.grid i.castSucc :=
  Arithmetic.sub_pos_direct (f.gridStrict i)

/-- Exact rational slope on piece `i`. -/
@[expose] def slope (f : PiecewiseMap) (i : Fin f.m) : Rational :=
  (f.val i.succ - f.val i.castSucc) / (f.grid i.succ - f.grid i.castSucc)

/-- Exact rational intercept on piece `i`. -/
@[expose] def intercept (f : PiecewiseMap) (i : Fin f.m) : Rational :=
  f.val i.castSucc - f.slope i * f.grid i.castSucc

/-- Affine evaluation formula `slope i * x + intercept i` on piece `i`. -/
@[expose] def pieceEval (f : PiecewiseMap) (i : Fin f.m) (x : Rational) : Rational :=
  f.slope i * x + f.intercept i

/-- `pieceEval` agrees with `val` at the left endpoint of piece `i`. -/
theorem pieceEval_left (f : PiecewiseMap) (i : Fin f.m) :
    f.pieceEval i (f.grid i.castSucc) = f.val i.castSucc := by
  unfold pieceEval intercept
  ring1

/-- `pieceEval` agrees with `val` at the right endpoint of piece `i`. -/
theorem pieceEval_right (f : PiecewiseMap) (i : Fin f.m) :
    f.pieceEval i (f.grid i.succ) = f.val i.succ := by
  unfold pieceEval intercept slope
  have hne : f.grid i.succ - f.grid i.castSucc ≠ 0 := ne_of_gt (f.pieceWidth_pos i)
  calc
    (f.val i.succ - f.val i.castSucc) / (f.grid i.succ - f.grid i.castSucc) * f.grid i.succ +
        (f.val i.castSucc -
          (f.val i.succ - f.val i.castSucc) / (f.grid i.succ - f.grid i.castSucc) *
            f.grid i.castSucc)
        = (f.val i.succ - f.val i.castSucc) / (f.grid i.succ - f.grid i.castSucc) *
            (f.grid i.succ - f.grid i.castSucc) + f.val i.castSucc := by ring1
    _ = (f.val i.succ - f.val i.castSucc) + f.val i.castSucc := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ hne]
    _ = f.val i.succ := by ring1

/-- Locate the first piece index `k` with `x ≤ f.grid (k + 1)` (or the rightmost piece). -/
@[expose] def findPieceAux (f : PiecewiseMap) (x : Rational) :
    (rem k : Nat) → k + rem + 1 = f.m → Fin f.m
  | 0, k, hsum => ⟨k, by omega0⟩
  | rem + 1, k, hsum =>
      if x ≤ f.grid ⟨k + 1, by omega0⟩ then
        ⟨k, by omega0⟩
      else
        findPieceAux f x rem (k + 1) (by omega0)

/-- Exact piecewise-affine evaluation `f.eval : ℚ → ℚ`. -/
@[expose] def eval (f : PiecewiseMap) (x : Rational) : Rational :=
  f.pieceEval (findPieceAux f x (f.m - 1) 0 (by have := f.mPos; omega0)) x

private theorem findPieceAux_spec (f : PiecewiseMap) (x : Rational) :
    ∀ (rem k : Nat) (hsum : k + rem + 1 = f.m) (i : Fin f.m),
      k ≤ i.val → (f.pieceBounds i).Contains x →
      let idx := findPieceAux f x rem k hsum
      idx = i ∨ (idx.val + 1 = i.val ∧ x = f.grid i.castSucc)
  | 0, k, hsum, i, hki, _ =>
      Or.inl (Fin.ext (show k = i.val by have := i.isLt; omega0))
  | rem + 1, k, hsum, i, hki, hx => by
      dsimp only [findPieceAux]
      by_cases hle : x ≤ f.grid ⟨k + 1, by omega0⟩
      · rw [ite_eq_left hle]
        by_cases hkiEq : k = i.val
        · exact Or.inl (Fin.ext hkiEq)
        · have hk1LeI : k + 1 ≤ i.val := by omega0
          have hGridLe : f.grid ⟨k + 1, by omega0⟩ ≤ f.grid i.castSucc :=
            f.grid_mono (show k + 1 ≤ i.val from hk1LeI)
          have hxEq : x = f.grid i.castSucc :=
            Basic.le_antisymm x (f.grid i.castSucc) (hle.trans hGridLe) hx.1
          by_cases hk1Eq : k + 1 = i.val
          · exact Or.inr ⟨hk1Eq, hxEq⟩
          · exfalso
            have hStrict : f.grid ⟨k + 1, by omega0⟩ < f.grid i.castSucc :=
              f.grid_strictMono (show k + 1 < i.val by omega0)
            exact lt_irrefl _ (lt_of_lt_of_le hStrict (hxEq ▸ hle))
      · rw [ite_eq_right hle]
        have hne : k ≠ i.val := by
          intro heq
          have hx2 : x ≤ f.grid ⟨k + 1, by omega0⟩ := by
            have hfin : i.succ = ⟨k + 1, by omega0⟩ :=
              Fin.ext (by change i.val + 1 = k + 1; omega0)
            exact hfin ▸ hx.2
          exact hle hx2
        exact findPieceAux_spec f x rem (k + 1) (by omega0) i (by omega0) hx

/-- On every closed piece `[grid i, grid (i + 1)]`, `f.eval x` equals the exact affine
formula `f.slope i * x + f.intercept i`. -/
theorem eval_eq_pieceEval (f : PiecewiseMap) (i : Fin f.m) {x : Rational}
    (hx : (f.pieceBounds i).Contains x) :
    f.eval x = f.pieceEval i x := by
  unfold eval
  rcases findPieceAux_spec f x (f.m - 1) 0 (by have := f.mPos; omega0) i (Nat.zero_le i.val) hx
    with hEq | ⟨hAdj, hxEq⟩
  · rw [hEq]
  · let idx := findPieceAux f x (f.m - 1) 0 (by have := f.mPos; omega0)
    have hGridEq : f.grid i.castSucc = f.grid idx.succ :=
      congrArg f.grid (Fin.ext hAdj.symm)
    have hValEq : f.val i.castSucc = f.val idx.succ :=
      congrArg f.val (Fin.ext hAdj.symm)
    change f.pieceEval idx x = f.pieceEval i x
    rw [hxEq, hGridEq, f.pieceEval_right idx, ← hGridEq, f.pieceEval_left i, hValEq]

/-- Exact vertex interpolation: `f.eval (f.grid k) = f.val k` for every grid node `k`. -/
theorem eval_grid (f : PiecewiseMap) (k : Fin (f.m + 1)) :
    f.eval (f.grid k) = f.val k := by
  by_cases hk : k.val < f.m
  · let i : Fin f.m := ⟨k.val, hk⟩
    have hfin : i.castSucc = k := Fin.ext rfl
    rw [← hfin]
    have hEv : f.eval (f.grid i.castSucc) = f.pieceEval i (f.grid i.castSucc) :=
      f.eval_eq_pieceEval i ⟨le_rfl, (f.gridStrict i).le⟩
    rw [hEv, f.pieceEval_left i]
  · have hkm : k.val = f.m := by have := k.isLt; omega0
    let i : Fin f.m := ⟨f.m - 1, by have := f.mPos; omega0⟩
    have hfin : i.succ = k := Fin.ext (by change f.m - 1 + 1 = k.val; have := f.mPos; omega0)
    rw [← hfin]
    have hEv : f.eval (f.grid i.succ) = f.pieceEval i (f.grid i.succ) :=
      f.eval_eq_pieceEval i ⟨(f.gridStrict i).le, le_rfl⟩
    rw [hEv, f.pieceEval_right i]

/-! ### Exact affine branch composition and Markov walk pullbacks -/

set_option genInjectivity false in
/-- An exact rational affine map `x ↦ slope * x + intercept`. -/
structure AffineBranch where
  /-- Rational slope `α`. -/
  slope : Rational
  /-- Rational intercept `β`. -/
  intercept : Rational
  deriving DecidableEq

constructive_injectivity AffineBranch

/-- Evaluate an `AffineBranch` at a rational point. -/
@[expose] def AffineBranch.eval (b : AffineBranch) (x : Rational) : Rational :=
  b.slope * x + b.intercept

/-- Identity affine branch `x ↦ x`. -/
@[expose] def AffineBranch.id : AffineBranch :=
  ⟨1, 0⟩

/-- Compose `b2 ∘ b1` (`(b2.comp b1).eval x = b2.eval (b1.eval x)`). -/
@[expose] def AffineBranch.comp (b2 b1 : AffineBranch) : AffineBranch :=
  ⟨b2.slope * b1.slope, b2.slope * b1.intercept + b2.intercept⟩

/-- Pointwise evaluation of `AffineBranch.comp`. -/
theorem AffineBranch.eval_comp (b2 b1 : AffineBranch) (x : Rational) :
    (b2.comp b1).eval x = b2.eval (b1.eval x) := by
  unfold eval comp
  ring1

/-- The affine branch of piece `i`. -/
@[expose] def pieceBranch (f : PiecewiseMap) (i : Fin f.m) : AffineBranch :=
  ⟨f.slope i, f.intercept i⟩

/-- Exact Markov covering relation: piece `i` covers piece `j` under `f`. -/
@[expose] def coversPiece (f : PiecewiseMap) (i j : Fin f.m) : Prop :=
  min (f.val i.castSucc) (f.val i.succ) ≤ f.grid j.castSucc ∧
  f.grid j.succ ≤ max (f.val i.castSucc) (f.val i.succ)

/-- Any covering piece `i → j` has nonzero slope (`f.slope i ≠ 0`). -/
theorem slope_ne_zero_of_covers {f : PiecewiseMap} {i j : Fin f.m}
    (h : f.coversPiece i j) : f.slope i ≠ 0 := by
  intro h0
  have hDiff0 : f.val i.succ - f.val i.castSucc = 0 := by
    have hmul := congrArg (fun z => z * (f.grid i.succ - f.grid i.castSucc)) h0
    unfold slope at hmul
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ (ne_of_gt (f.pieceWidth_pos i))] at hmul
    have hr : (0 : Rational) * (f.grid i.succ - f.grid i.castSucc) = 0 := by ring1
    rw [hr] at hmul; exact hmul
  have hValEq : f.val i.succ = f.val i.castSucc := by
    have ha := congrArg (fun z => z + f.val i.castSucc) hDiff0
    have hl : f.val i.succ - f.val i.castSucc + f.val i.castSucc = f.val i.succ := by ring1
    have hr : 0 + f.val i.castSucc = f.val i.castSucc := by ring1
    rw [hl, hr] at ha; exact ha
  have h1 := h.1
  have h2 := h.2
  rw [hValEq] at h1 h2
  have hmin : min (f.val i.castSucc) (f.val i.castSucc) = f.val i.castSucc :=
    Basic.le_antisymm _ _ (Basic.min_le_left _ _) (Basic.le_min le_rfl le_rfl)
  have hmax : max (f.val i.castSucc) (f.val i.castSucc) = f.val i.castSucc :=
    Basic.le_antisymm _ _ (Basic.max_le le_rfl le_rfl) (Basic.le_max_left _ _)
  rw [hmin] at h1; rw [hmax] at h2
  exact lt_irrefl _ (lt_of_lt_of_le (f.gridStrict j) (h2.trans h1))

set_option genInjectivity false in
/-- Exact affine pullback of a target interval `target` along `n` steps of `f`
starting in piece `i`. -/
structure ExactBranchPullback (f : PiecewiseMap) (n : Nat) (i : Fin f.m)
    (target : Interval.Bounds) where
  /-- Exact closed rational subinterval `J_w ⊆ pieceBounds i`. -/
  sub : Interval.Bounds
  /-- `J_w` refines `pieceBounds i`. -/
  refines : sub.Refines (f.pieceBounds i)
  /-- `J_w` has strictly positive width. -/
  widthPos : 0 < sub.width
  /-- Exact affine formula `x ↦ α x + β` for `f^[n]` on `J_w`. -/
  branch : AffineBranch
  /-- Nonzero slope `α ≠ 0`. -/
  slopeNe : branch.slope ≠ 0
  /-- `f^[n]` equals `branch.eval` identically on `J_w`. -/
  agree : ∀ x : Rational, sub.Contains x → iterateMap f.eval n x = branch.eval x
  /-- `branch` maps `J_w` bijectively onto `target` (preserving or reversing endpoints). -/
  bijEndpoints :
    (0 < branch.slope ∧ branch.eval sub.lower = target.lower ∧
      branch.eval sub.upper = target.upper) ∨
    (branch.slope < 0 ∧ branch.eval sub.upper = target.lower ∧
      branch.eval sub.lower = target.upper)

constructive_injectivity ExactBranchPullback

/-- Transport an `ExactBranchPullback` along equal piece index and target bounds,
preserving `sub` and `branch` definitionally. -/
@[expose] def ExactBranchPullback.castEnds {f : PiecewiseMap} {n : Nat} {i i' : Fin f.m}
    {target target' : Interval.Bounds}
    (pb : ExactBranchPullback f n i target) (hi : i = i') (ht : target = target') :
    ExactBranchPullback f n i' target' :=
  { sub := pb.sub
    refines := hi ▸ pb.refines
    widthPos := pb.widthPos
    branch := pb.branch
    slopeNe := pb.slopeNe
    agree := pb.agree
    bijEndpoints := ht ▸ pb.bijEndpoints }

/-- Exact 1-step inverse pullback of any positive-width subinterval `K ⊆ pieceBounds j`
along a covering piece `i → j`. -/
def exactPullbackStep (f : PiecewiseMap) (i j : Fin f.m) (hCov : f.coversPiece i j)
    (K : Interval.Bounds) (hKRef : K.Refines (f.pieceBounds j)) (hKw : 0 < K.width) :
    { pb : ExactBranchPullback f 1 i K //
        pb.branch = f.pieceBranch i ∧
        ∀ x : Rational, pb.sub.Contains x → K.Contains (f.eval x) } := by
  let s := f.slope i
  let b := f.intercept i
  have hsNe : s ≠ 0 := slope_ne_zero_of_covers hCov
  let inv (y : Rational) : Rational := (y - b) / s
  have hInvEval : ∀ y : Rational, f.pieceEval i (inv y) = y := fun y => by
    dsimp only [inv, pieceEval]
    have h1 : s * ((y - b) / s) = y - b := mul_div_cancel_rat hsNe
    change s * ((y - b) / s) + b = y
    rw [h1]; ring1
  have hInvOfVal : ∀ z : Rational, inv (f.pieceEval i z) = z := fun z => by
    dsimp only [inv, pieceEval]
    change (s * z + b - b) / s = z
    have h1 : s * z + b - b = z * s := by ring1
    rw [h1]; exact mul_div_cancel_right_rat hsNe
  have hKL : min (f.val i.castSucc) (f.val i.succ) ≤ K.lower := hCov.1.trans hKRef.1
  have hKU : K.upper ≤ max (f.val i.castSucc) (f.val i.succ) := hKRef.2.trans hCov.2
  have hKLtU : K.lower < K.upper := by
    have h := Arithmetic.add_lt_add_right_direct hKw K.lower
    have hl : 0 + K.lower = K.lower := by ring1
    have hr : K.width + K.lower = K.upper := by unfold Interval.Bounds.width; ring1
    rw [hl, hr] at h; exact h
  by_cases hsPos : 0 < s
  · have hValLt : f.val i.castSucc < f.val i.succ := by
      have hmul := Arithmetic.mul_pos_direct hsPos (f.pieceWidth_pos i)
      dsimp only [s, slope] at hmul
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ (ne_of_gt (f.pieceWidth_pos i))] at hmul
      have h1 := Arithmetic.add_lt_add_right_direct hmul (f.val i.castSucc)
      have hl : 0 + f.val i.castSucc = f.val i.castSucc := by ring1
      have hr : f.val i.succ - f.val i.castSucc + f.val i.castSucc = f.val i.succ := by ring1
      rw [hl, hr] at h1; exact h1
    have hInvMono : ∀ {u v : Rational}, u ≤ v → inv u ≤ inv v := fun {u v} huv => by
      refine Arithmetic.le_of_mul_le_mul_right_direct ?_ hsPos
      dsimp only [inv]
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ hsNe, Fraction.Field.div_mul_cancel_of_ne _ _ hsNe]
      exact Arithmetic.add_le_add_right_direct huv (-b)
    have hInvStrict : ∀ {u v : Rational}, u < v → inv u < inv v := fun {u v} huv => by
      refine Arithmetic.lt_of_mul_lt_mul_right_direct ?_ hsPos
      dsimp only [inv]
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ hsNe, Fraction.Field.div_mul_cancel_of_ne _ _ hsNe]
      exact Arithmetic.add_lt_add_right_direct huv (-b)
    have hLoGe : f.grid i.castSucc ≤ inv K.lower := by
      have h1 : f.val i.castSucc ≤ K.lower := (Basic.le_min le_rfl hValLt.le).trans hKL
      have h2 := hInvMono h1
      rw [← f.pieceEval_left i, hInvOfVal] at h2; exact h2
    have hHiLe : inv K.upper ≤ f.grid i.succ := by
      have h1 : K.upper ≤ f.val i.succ := hKU.trans (Basic.max_le hValLt.le le_rfl)
      have h2 := hInvMono h1
      rw [← f.pieceEval_right i, hInvOfVal] at h2; exact h2
    have hLoLtHi : inv K.lower < inv K.upper := hInvStrict hKLtU
    let sub : Interval.Bounds := ⟨inv K.lower, inv K.upper, hLoLtHi.le⟩
    refine
      ⟨{ sub := sub
         refines := ⟨hLoGe, hHiLe⟩
         widthPos := Arithmetic.sub_pos_direct hLoLtHi
         branch := f.pieceBranch i
         slopeNe := hsNe
         agree := fun x hx => by
           change f.eval x = f.pieceEval i x
           exact f.eval_eq_pieceEval i ⟨hLoGe.trans hx.1, hx.2.trans hHiLe⟩
         bijEndpoints := Or.inl ⟨hsPos, hInvEval K.lower, hInvEval K.upper⟩ },
       rfl, fun x hx => by
         rw [f.eval_eq_pieceEval i ⟨hLoGe.trans hx.1, hx.2.trans hHiLe⟩]
         constructor
         · have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hx.1 hsPos.le
           have h2 := Arithmetic.add_le_add_right_direct h1 b
           change f.pieceEval i (inv K.lower) ≤ f.pieceEval i x at h2
           rwa [hInvEval] at h2
         · have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hx.2 hsPos.le
           have h2 := Arithmetic.add_le_add_right_direct h1 b
           change f.pieceEval i x ≤ f.pieceEval i (inv K.upper) at h2
           rwa [hInvEval] at h2⟩
  · have hsNeg : s < 0 := lt_of_le_of_ne (le_of_not_gt hsPos) hsNe
    have hNegSPos : 0 < -s := neg_pos_of_neg hsNeg
    have hValGt : f.val i.succ < f.val i.castSucc := by
      have hmul := Arithmetic.mul_pos_direct hNegSPos (f.pieceWidth_pos i)
      have hl : -s * (f.grid i.succ - f.grid i.castSucc) =
          -(s * (f.grid i.succ - f.grid i.castSucc)) := by ring1
      rw [hl] at hmul
      dsimp only [s, slope] at hmul
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ (ne_of_gt (f.pieceWidth_pos i))] at hmul
      have h1 := Arithmetic.add_lt_add_right_direct hmul (f.val i.succ)
      have hl2 : 0 + f.val i.succ = f.val i.succ := by ring1
      have hr2 : -(f.val i.succ - f.val i.castSucc) + f.val i.succ = f.val i.castSucc := by ring1
      rw [hl2, hr2] at h1; exact h1
    have hInvAnti : ∀ {u v : Rational}, u ≤ v → inv v ≤ inv u := fun {u v} huv => by
      refine Arithmetic.le_of_mul_le_mul_right_direct ?_ hNegSPos
      have hl : inv v * -s = -(inv v * s) := by ring1
      have hr : inv u * -s = -(inv u * s) := by ring1
      rw [hl, hr]
      dsimp only [inv]
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ hsNe, Fraction.Field.div_mul_cancel_of_ne _ _ hsNe]
      have h1 := Arithmetic.neg_le_neg_direct (Arithmetic.add_le_add_right_direct huv (-b))
      have ha : -(v + -b) = -(v - b) := by ring1
      have hb : -(u + -b) = -(u - b) := by ring1
      rw [ha, hb] at h1; exact h1
    have hInvStrictAnti : ∀ {u v : Rational}, u < v → inv v < inv u := fun {u v} huv => by
      refine Arithmetic.lt_of_mul_lt_mul_right_direct ?_ hNegSPos
      have hl : inv v * -s = -(inv v * s) := by ring1
      have hr : inv u * -s = -(inv u * s) := by ring1
      rw [hl, hr]
      dsimp only [inv]
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ hsNe, Fraction.Field.div_mul_cancel_of_ne _ _ hsNe]
      have h1 := Arithmetic.neg_lt_neg_direct (Arithmetic.add_lt_add_right_direct huv (-b))
      have ha : -(v + -b) = -(v - b) := by ring1
      have hb : -(u + -b) = -(u - b) := by ring1
      rw [ha, hb] at h1; exact h1
    have hLoGe : f.grid i.castSucc ≤ inv K.upper := by
      have h1 : K.upper ≤ f.val i.castSucc := hKU.trans (Basic.max_le le_rfl hValGt.le)
      have h2 := hInvAnti h1
      rw [← f.pieceEval_left i, hInvOfVal] at h2; exact h2
    have hHiLe : inv K.lower ≤ f.grid i.succ := by
      have h1 : f.val i.succ ≤ K.lower := (Basic.le_min hValGt.le le_rfl).trans hKL
      have h2 := hInvAnti h1
      rw [← f.pieceEval_right i, hInvOfVal] at h2; exact h2
    have hLoLtHi : inv K.upper < inv K.lower := hInvStrictAnti hKLtU
    let sub : Interval.Bounds := ⟨inv K.upper, inv K.lower, hLoLtHi.le⟩
    refine
      ⟨{ sub := sub
         refines := ⟨hLoGe, hHiLe⟩
         widthPos := Arithmetic.sub_pos_direct hLoLtHi
         branch := f.pieceBranch i
         slopeNe := hsNe
         agree := fun x hx => by
           change f.eval x = f.pieceEval i x
           exact f.eval_eq_pieceEval i ⟨hLoGe.trans hx.1, hx.2.trans hHiLe⟩
         bijEndpoints := Or.inr ⟨hsNeg, hInvEval K.lower, hInvEval K.upper⟩ },
       rfl, fun x hx => by
         rw [f.eval_eq_pieceEval i ⟨hLoGe.trans hx.1, hx.2.trans hHiLe⟩]
         constructor
         · have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hx.2 hNegSPos.le
           have h2 := Arithmetic.neg_le_neg_direct h1
           have hl : -(-s * inv K.lower) = s * inv K.lower := by ring1
           have hr : -(-s * x) = s * x := by ring1
           rw [hl, hr] at h2
           have h3 := Arithmetic.add_le_add_right_direct h2 b
           change f.pieceEval i (inv K.lower) ≤ f.pieceEval i x at h3
           rwa [hInvEval] at h3
         · have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hx.1 hNegSPos.le
           have h2 := Arithmetic.neg_le_neg_direct h1
           have hl : -(-s * x) = s * x := by ring1
           have hr : -(-s * inv K.upper) = s * inv K.upper := by ring1
           rw [hl, hr] at h2
           have h3 := Arithmetic.add_le_add_right_direct h2 b
           change f.pieceEval i x ≤ f.pieceEval i (inv K.upper) at h3
           rwa [hInvEval] at h3⟩

/-- Pull back a finite Markov walk `w : Fin (n + 1) → Fin f.m` (`n ≥ 1`) to an exact
affine branch on `sub ⊆ pieceBounds (w 0)` mapping bijectively onto `pieceBounds (w n)`. -/
def exactPullbackWalk (f : PiecewiseMap) :
    (n : Nat) → (hn : 0 < n) →
    (w : Fin (n + 1) → Fin f.m) →
    (∀ t : Fin n, f.coversPiece (w t.castSucc) (w t.succ)) →
    { pb : ExactBranchPullback f n (w ⟨0, Nat.zero_lt_succ n⟩)
             (f.pieceBounds (w ⟨n, Nat.lt_succ_self n⟩)) //
        ∀ x : Rational, pb.sub.Contains x →
          ∀ s : Fin (n + 1), (f.pieceBounds (w s)).Contains (iterateMap f.eval s.val x) }
  | 0, hn, _, _ => (Nat.lt_irrefl 0 hn).elim
  | 1, _, w, hAdj =>
      let j := w ⟨1, by decide⟩
      let i := w ⟨0, by decide⟩
      let st := exactPullbackStep f i j (hAdj ⟨0, by decide⟩)
        (f.pieceBounds j) ⟨le_rfl, le_rfl⟩ (f.pieceWidth_pos j)
      ⟨st.1, fun x hx s => by
        cases hs : s.val with
        | zero =>
            have hs0 : s = ⟨0, by decide⟩ := Fin.ext hs
            rw [hs0]
            exact ⟨st.1.refines.1.trans hx.1, hx.2.trans st.1.refines.2⟩
        | succ s' =>
            have hs0 : s' = 0 := by have := s.isLt; omega0
            subst hs0
            have hs1 : s = ⟨1, by decide⟩ := Fin.ext hs
            rw [hs1]
            exact st.2.2 x hx⟩
  | n + 2, _, w, hAdj =>
      let wTail : Fin (n + 2) → Fin f.m := fun s => w s.succ
      have hAdjTail : ∀ t : Fin (n + 1), f.coversPiece (wTail t.castSucc) (wTail t.succ) :=
        fun t => hAdj t.succ
      let tail := exactPullbackWalk f (n + 1) (Nat.succ_pos n) wTail hAdjTail
      let i := w ⟨0, Nat.zero_lt_succ _⟩
      let j := w ⟨1, by omega0⟩
      have hCov0 : f.coversPiece i j := hAdj ⟨0, Nat.zero_lt_succ _⟩
      let st := exactPullbackStep f i j hCov0 tail.1.sub tail.1.refines tail.1.widthPos
      let br := tail.1.branch.comp st.1.branch
      have hSlopeNe : br.slope ≠ 0 := by
        dsimp only [br, AffineBranch.comp]
        exact ExplicitField.mul_ne_zero tail.1.slopeNe st.1.slopeNe
      have hAgree : ∀ x : Rational, st.1.sub.Contains x →
          iterateMap f.eval (n + 2) x = br.eval x := fun x hx => by
        have h1 : iterateMap f.eval (n + 2) x = iterateMap f.eval (n + 1) (f.eval x) := by
          have heq : n + 2 = 1 + (n + 1) := by omega0
          rw [heq, iterateMap_add]; rfl
        rw [h1, tail.1.agree (f.eval x) (st.2.2 x hx)]
        have hst := st.1.agree x hx
        change f.eval x = st.1.branch.eval x at hst
        rw [hst, AffineBranch.eval_comp]
      have hBij :
          (0 < br.slope ∧
            br.eval st.1.sub.lower = f.grid (w ⟨n + 2, Nat.lt_succ_self _⟩).castSucc ∧
            br.eval st.1.sub.upper = f.grid (w ⟨n + 2, Nat.lt_succ_self _⟩).succ) ∨
          (br.slope < 0 ∧
            br.eval st.1.sub.upper = f.grid (w ⟨n + 2, Nat.lt_succ_self _⟩).castSucc ∧
            br.eval st.1.sub.lower = f.grid (w ⟨n + 2, Nat.lt_succ_self _⟩).succ) := by
        dsimp only [br]
        rw [AffineBranch.eval_comp, AffineBranch.eval_comp]
        rcases st.1.bijEndpoints with ⟨hs1, hl1, hu1⟩ | ⟨hs1, hu1, hl1⟩
        · rcases tail.1.bijEndpoints with ⟨hs2, hl2, hu2⟩ | ⟨hs2, hu2, hl2⟩
          · exact Or.inl
              ⟨Arithmetic.mul_pos_direct hs2 hs1, by rw [hl1]; exact hl2, by rw [hu1]; exact hu2⟩
          · have hneg : tail.1.branch.slope * st.1.branch.slope < 0 := by
              have hp := Arithmetic.mul_pos_direct (neg_pos_of_neg hs2) hs1
              have h1 := Arithmetic.add_lt_add_right_direct hp
                (tail.1.branch.slope * st.1.branch.slope)
              have hl : 0 + tail.1.branch.slope * st.1.branch.slope =
                  tail.1.branch.slope * st.1.branch.slope := by ring1
              have hr : -tail.1.branch.slope * st.1.branch.slope +
                  tail.1.branch.slope * st.1.branch.slope = 0 := by ring1
              rw [hl, hr] at h1; exact h1
            exact Or.inr ⟨hneg, by rw [hu1]; exact hu2, by rw [hl1]; exact hl2⟩
        · rcases tail.1.bijEndpoints with ⟨hs2, hl2, hu2⟩ | ⟨hs2, hu2, hl2⟩
          · have hneg : tail.1.branch.slope * st.1.branch.slope < 0 := by
              have hp := Arithmetic.mul_pos_direct hs2 (neg_pos_of_neg hs1)
              have h1 := Arithmetic.add_lt_add_right_direct hp
                (tail.1.branch.slope * st.1.branch.slope)
              have hl : 0 + tail.1.branch.slope * st.1.branch.slope =
                  tail.1.branch.slope * st.1.branch.slope := by ring1
              have hr : tail.1.branch.slope * -st.1.branch.slope +
                  tail.1.branch.slope * st.1.branch.slope = 0 := by ring1
              rw [hl, hr] at h1; exact h1
            exact Or.inr ⟨hneg, by rw [hu1]; exact hl2, by rw [hl1]; exact hu2⟩
          · have hpos : 0 < tail.1.branch.slope * st.1.branch.slope := by
              have hp := Arithmetic.mul_pos_direct (neg_pos_of_neg hs2) (neg_pos_of_neg hs1)
              have hr : -tail.1.branch.slope * -st.1.branch.slope =
                  tail.1.branch.slope * st.1.branch.slope := by ring1
              rw [hr] at hp; exact hp
            exact Or.inl ⟨hpos, by rw [hl1]; exact hu2, by rw [hu1]; exact hl2⟩
      ⟨{ sub := st.1.sub
         refines := st.1.refines
         widthPos := st.1.widthPos
         branch := br
         slopeNe := hSlopeNe
         agree := hAgree
         bijEndpoints := hBij },
       fun x hx s => by
         cases hs : s.val with
         | zero =>
             have hs0 : s = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hs
             rw [hs0]
             exact ⟨st.1.refines.1.trans hx.1, hx.2.trans st.1.refines.2⟩
         | succ s' =>
             have hs1 : iterateMap f.eval (s' + 1) x = iterateMap f.eval s' (f.eval x) := by
               have heq : s' + 1 = 1 + s' := by omega0
               rw [heq, iterateMap_add]; rfl
             have hfin : s = Fin.succ ⟨s', by have := s.isLt; omega0⟩ := Fin.ext hs
             rw [hfin]
             change (f.pieceBounds (wTail ⟨s', by have := s.isLt; omega0⟩)).Contains
               (iterateMap f.eval (s' + 1) x)
             rw [hs1]
             exact tail.2 (f.eval x) (st.2.2 x hx) ⟨s', by have := s.isLt; omega0⟩⟩

/-! ### Exact rational fixed-point formula `x_w = β_w / (1 - α_w) ∈ ℚ` -/

/-- For any self-covering exact affine branch `pb : ExactBranchPullback f n i (f.pieceBounds i)`
with `pb.branch.slope ≠ 1`, the exact rational number `x_w = pb.branch.intercept / (1 - pb.branch.slope)`
lies in `pb.sub` and satisfies `iterateMap f.eval n x_w = x_w` as an exact equality in `ℚ`. -/
def exactFixedPointOfLoop {f : PiecewiseMap} {n : Nat} {i : Fin f.m}
    (pb : ExactBranchPullback f n i (f.pieceBounds i))
    (hSlopeNe1 : pb.branch.slope ≠ 1) :
    { x : Rational // pb.sub.Contains x ∧ iterateMap f.eval n x = x } := by
  let α := pb.branch.slope
  let β := pb.branch.intercept
  have h1mNe : 1 - α ≠ 0 := fun h0 => hSlopeNe1 (by
    have h := congrArg (fun z => z + α) h0
    have hl : 1 - α + α = 1 := by ring1
    have hr : 0 + α = α := by ring1
    rw [hl, hr] at h; exact h.symm)
  let x : Rational := β / (1 - α)
  have hxEq : α * x + β = x := by
    dsimp only [x]
    calc
      α * (β / (1 - α)) + β = α * (β / (1 - α)) + (1 - α) * (β / (1 - α)) := by
            rw [mul_div_cancel_rat h1mNe]
      _ = β / (1 - α) := by ring1
  have hxIn : pb.sub.Contains x := by
    rcases pb.bijEndpoints with ⟨hPos, hLo, hHi⟩ | ⟨hNeg, hHi, hLo⟩
    · have hαGt1 : 1 < α := by
        have hwEq : α * pb.sub.width = (f.pieceBounds i).width := by
          unfold Interval.Bounds.width
          rw [← hLo, ← hHi]
          unfold AffineBranch.eval; ring1
        have hwLe : pb.sub.width ≤ (f.pieceBounds i).width := by
          unfold Interval.Bounds.width
          exact Arithmetic.add_le_add_direct pb.refines.2 (Arithmetic.neg_le_neg_direct pb.refines.1)
        rw [← hwEq] at hwLe
        have h1Le : 1 ≤ α := by
          refine Arithmetic.le_of_mul_le_mul_right_direct ?_ pb.widthPos
          have hl : (1 : Rational) * pb.sub.width = pb.sub.width := by ring1
          rw [hl]; exact hwLe
        exact lt_of_le_of_ne h1Le hSlopeNe1.symm
      have hαm1Pos : 0 < α - 1 := Arithmetic.sub_pos_direct hαGt1
      have hLoLe : pb.sub.lower ≤ x := by
        refine Arithmetic.le_of_mul_le_mul_right_direct ?_ hαm1Pos
        have h1 : α * pb.sub.lower + β ≤ pb.sub.lower := by
          change pb.branch.eval pb.sub.lower ≤ pb.sub.lower
          rw [hLo]; exact pb.refines.1
        have h2 := Arithmetic.add_le_add_right_direct h1 (-pb.sub.lower - β)
        have hl : α * pb.sub.lower + β + (-pb.sub.lower - β) = pb.sub.lower * (α - 1) := by ring1
        have hr : pb.sub.lower + (-pb.sub.lower - β) = -β := by ring1
        rw [hl, hr] at h2
        have hxMul : x * (α - 1) = -β := by
          dsimp only [x]
          have h1m : α - 1 = -(1 - α) := by ring1
          rw [h1m]
          calc
            β / (1 - α) * -(1 - α) = -(β / (1 - α) * (1 - α)) := by ring1
            _ = -β := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ h1mNe]
        rw [hxMul]; exact h2
      have hHiGe : x ≤ pb.sub.upper := by
        refine Arithmetic.le_of_mul_le_mul_right_direct ?_ hαm1Pos
        have h1 : pb.sub.upper ≤ α * pb.sub.upper + β := by
          change pb.sub.upper ≤ pb.branch.eval pb.sub.upper
          rw [hHi]; exact pb.refines.2
        have h2 := Arithmetic.add_le_add_right_direct h1 (-pb.sub.upper - β)
        have hl : pb.sub.upper + (-pb.sub.upper - β) = -β := by ring1
        have hr : α * pb.sub.upper + β + (-pb.sub.upper - β) = pb.sub.upper * (α - 1) := by ring1
        rw [hl, hr] at h2
        have hxMul : x * (α - 1) = -β := by
          dsimp only [x]
          have h1m : α - 1 = -(1 - α) := by ring1
          rw [h1m]
          calc
            β / (1 - α) * -(1 - α) = -(β / (1 - α) * (1 - α)) := by ring1
            _ = -β := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ h1mNe]
        rw [hxMul]; exact h2
      exact ⟨hLoLe, hHiGe⟩
    · have h1mPos : 0 < 1 - α := Arithmetic.sub_pos_direct (hNeg.trans (by decide))
      have hLoLe : pb.sub.lower ≤ x := by
        refine Arithmetic.le_of_mul_le_mul_right_direct ?_ h1mPos
        have h1 : pb.sub.lower ≤ α * pb.sub.lower + β := by
          change pb.sub.lower ≤ pb.branch.eval pb.sub.lower
          rw [hLo]; exact pb.sub.valid.trans pb.refines.2
        have h2 := Arithmetic.add_le_add_right_direct h1 (-α * pb.sub.lower)
        have hl : pb.sub.lower + -α * pb.sub.lower = pb.sub.lower * (1 - α) := by ring1
        have hr : α * pb.sub.lower + β + -α * pb.sub.lower = β := by ring1
        rw [hl, hr] at h2
        have hxMul : x * (1 - α) = β := Fraction.Field.div_mul_cancel_of_ne _ _ h1mNe
        rw [hxMul]; exact h2
      have hHiGe : x ≤ pb.sub.upper := by
        refine Arithmetic.le_of_mul_le_mul_right_direct ?_ h1mPos
        have h1 : α * pb.sub.upper + β ≤ pb.sub.upper := by
          change pb.branch.eval pb.sub.upper ≤ pb.sub.upper
          rw [hHi]; exact pb.refines.1.trans pb.sub.valid
        have h2 := Arithmetic.add_le_add_right_direct h1 (-α * pb.sub.upper)
        have hl : α * pb.sub.upper + β + -α * pb.sub.upper = β := by ring1
        have hr : pb.sub.upper + -α * pb.sub.upper = pb.sub.upper * (1 - α) := by ring1
        rw [hl, hr] at h2
        have hxMul : x * (1 - α) = β := Fraction.Field.div_mul_cancel_of_ne _ _ h1mNe
        rw [hxMul]; exact h2
      exact ⟨hLoLe, hHiGe⟩
  exact ⟨x, hxIn, (pb.agree x hxIn).trans hxEq⟩

/-! ### Exact rational periodic-orbit certificate (`ExactRatOrbit`) -/

set_option genInjectivity false in
/-- An exact rational periodic orbit of minimal period `n ≥ 1` for a piecewise-affine
map `f : ℚ → ℚ`, carrying the literal rational point `point ∈ ℚ` and its exact rational
multiplier `multiplier ∈ ℚ`. -/
structure ExactRatOrbit (f : PiecewiseMap) (n : Nat) where
  /-- Period positivity `0 < n`. -/
  nPos : 0 < n
  /-- Exact rational periodic point `x ∈ ℚ`. -/
  point : Rational
  /-- Exact rational multiplier `α_w ∈ ℚ` along the cycle branch. -/
  multiplier : Rational
  /-- `point` lies in the domain `[grid 0, grid m]`. -/
  inDomain : f.domain.Contains point
  /-- Exact equality `f^[n](point) = point` in `ℚ`. -/
  fixed : iterateMap f.eval n point = point
  /-- Exact minimal period: no smaller positive iterate fixes `point`. -/
  minimal : ∀ d : Nat, 0 < d → d < n → iterateMap f.eval d point ≠ point

constructive_injectivity ExactRatOrbit

/-! ### Exact-`ℚ` Period-Three and Sharkovsky theorems for connect-the-dots 3-cycles -/

/-- Connect-the-dots piecewise-affine 3-cycle map on `a < b < c` with
`f(a) = b`, `f(b) = c`, `f(c) = a`. -/
@[expose] def connectThreeCycle (a b c : Rational) (hab : a < b) (hbc : b < c) : PiecewiseMap :=
  { m := 2
    mPos := by decide
    grid := fun k => match k.val with | 0 => a | 1 => b | _ => c
    gridStrict := fun i => by
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero => exact hab
      | succ iv' =>
          cases iv' with
          | zero => exact hbc
          | succ _ => omega0
    val := fun k => match k.val with | 0 => b | 1 => c | _ => a }

/-- Piece `0` (`[a, b]`) covers piece `1` (`[b, c]`) in `connectThreeCycle`. -/
theorem connectThreeCycle_cover01 (a b c : Rational) (hab : a < b) (hbc : b < c) :
    (connectThreeCycle a b c hab hbc).coversPiece
      ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ :=
  ⟨Basic.min_le_left b c, Basic.le_max_right b c⟩

/-- Piece `1` (`[b, c]`) covers piece `0` (`[a, b]`) in `connectThreeCycle`. -/
theorem connectThreeCycle_cover10 (a b c : Rational) (hab : a < b) (hbc : b < c) :
    (connectThreeCycle a b c hab hbc).coversPiece
      ⟨1, Nat.lt_succ_self 1⟩ ⟨0, Nat.zero_lt_succ 1⟩ :=
  ⟨Basic.min_le_right c a, hbc.le.trans (Basic.le_max_left c a)⟩

/-- Piece `1` (`[b, c]`) covers piece `1` (`[b, c]`) in `connectThreeCycle`. -/
theorem connectThreeCycle_cover11 (a b c : Rational) (hab : a < b) (hbc : b < c) :
    (connectThreeCycle a b c hab hbc).coversPiece
      ⟨1, Nat.lt_succ_self 1⟩ ⟨1, Nat.lt_succ_self 1⟩ :=
  ⟨(Basic.min_le_right c a).trans hab.le, Basic.le_max_left c a⟩

/-- Exact slope bounds for `connectThreeCycle`: `f.slope 1 < -1`. -/
private theorem connectThreeCycle_slope1_lt_neg_one (a b c : Rational) (hab : a < b) (hbc : b < c) :
    (connectThreeCycle a b c hab hbc).slope ⟨1, Nat.lt_succ_self 1⟩ < -1 := by
  have hcb : 0 < c - b := Arithmetic.sub_pos_direct hbc
  refine Arithmetic.lt_of_mul_lt_mul_right_direct ?_ hcb
  change ((a - c) / (c - b)) * (c - b) < (-1) * (c - b)
  rw [Fraction.Field.div_mul_cancel_of_ne _ _ (ne_of_gt hcb)]
  have h1 := Arithmetic.add_lt_add_right_direct hab (-c)
  have hl : a + -c = a - c := by ring1
  have hr : b + -c = (-1) * (c - b) := by ring1
  rw [hl, hr] at h1; exact h1

/-- Cycle walk `0 → 1 → … → 1 → 0` of length `n ≥ 2` on a 2-piece map. -/
private def connectCycleWalk (n : Nat) (i : Fin (n + 1)) : Fin 2 :=
  if i.val = 0 ∨ i.val = n then ⟨0, Nat.zero_lt_succ 1⟩ else ⟨1, Nat.lt_succ_self 1⟩

private theorem connectCycleWalk_zero (n : Nat) :
    connectCycleWalk n ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, Nat.zero_lt_succ 1⟩ := by
  unfold connectCycleWalk
  exact ite_eq_left (Or.inl rfl)

private theorem connectCycleWalk_end (n : Nat) :
    connectCycleWalk n ⟨n, Nat.lt_succ_self n⟩ = ⟨0, Nat.zero_lt_succ 1⟩ := by
  unfold connectCycleWalk
  exact ite_eq_left (Or.inr rfl)

private theorem connectCycleWalk_mid (n : Nat) (k : Nat) (hk0 : 0 < k) (hkn : k < n) :
    connectCycleWalk n ⟨k, Nat.lt_succ_of_lt hkn⟩ = ⟨1, Nat.lt_succ_self 1⟩ := by
  unfold connectCycleWalk
  exact ite_eq_right (show ¬ (k = 0 ∨ k = n) by omega0)

private theorem connectCycleWalk_valid (a b c : Rational) (hab : a < b) (hbc : b < c)
    (n : Nat) (hn : 2 ≤ n) (t : Fin n) :
    (connectThreeCycle a b c hab hbc).coversPiece
      (connectCycleWalk n t.castSucc) (connectCycleWalk n t.succ) := by
  unfold connectCycleWalk
  have htLt : t.val < n := t.isLt
  by_cases ht0 : t.val = 0
  · have h1 : t.val = 0 ∨ t.val = n := Or.inl ht0
    have h2 : ¬ (t.val + 1 = 0 ∨ t.val + 1 = n) := by omega0
    change (connectThreeCycle a b c hab hbc).coversPiece
      (if t.val = 0 ∨ t.val = n then ⟨0, Nat.zero_lt_succ 1⟩ else ⟨1, Nat.lt_succ_self 1⟩)
      (if t.val + 1 = 0 ∨ t.val + 1 = n then ⟨0, Nat.zero_lt_succ 1⟩ else ⟨1, Nat.lt_succ_self 1⟩)
    rw [ite_eq_left h1, ite_eq_right h2]
    exact connectThreeCycle_cover01 a b c hab hbc
  · have h1 : ¬ (t.val = 0 ∨ t.val = n) := by omega0
    change (connectThreeCycle a b c hab hbc).coversPiece
      (if t.val = 0 ∨ t.val = n then ⟨0, Nat.zero_lt_succ 1⟩ else ⟨1, Nat.lt_succ_self 1⟩)
      (if t.val + 1 = 0 ∨ t.val + 1 = n then ⟨0, Nat.zero_lt_succ 1⟩ else ⟨1, Nat.lt_succ_self 1⟩)
    rw [ite_eq_right h1]
    by_cases hlast : t.val + 1 = n
    · rw [ite_eq_left (Or.inr hlast)]
      exact connectThreeCycle_cover10 a b c hab hbc
    · rw [ite_eq_right (by omega0)]
      exact connectThreeCycle_cover11 a b c hab hbc

private theorem pullbackWalk_slope_ne_one_of_connect (a b c : Rational) (hab : a < b) (hbc : b < c)
    (n : Nat) (hn : 2 ≤ n) :
    let f := connectThreeCycle a b c hab hbc
    let res := exactPullbackWalk f n (by omega0) (connectCycleWalk n)
      (connectCycleWalk_valid a b c hab hbc n hn)
    res.1.branch.slope ≠ 1 := by
  intro f res hEq1
  let pb := res.1.castEnds (connectCycleWalk_zero n) (congrArg f.pieceBounds (connectCycleWalk_end n))
  have hBij := pb.bijEndpoints
  rcases hBij with ⟨_, hLo, hHi⟩ | ⟨hNeg, _, _⟩
  · have hSubEq : pb.sub.lower = a ∧ pb.sub.upper = b := by
      have hw : pb.sub.upper - pb.sub.lower = b - a := by
        have h1 : pb.branch.eval pb.sub.upper - pb.branch.eval pb.sub.lower = b - a := by
          rw [hLo, hHi]; rfl
        unfold AffineBranch.eval at h1
        change pb.branch.slope * pb.sub.upper + pb.branch.intercept -
            (pb.branch.slope * pb.sub.lower + pb.branch.intercept) = b - a at h1
        rw [show pb.branch.slope = 1 from hEq1] at h1
        have hl : 1 * pb.sub.upper + pb.branch.intercept -
            (1 * pb.sub.lower + pb.branch.intercept) = pb.sub.upper - pb.sub.lower := by ring1
        rw [hl] at h1; exact h1
      have hRef := pb.refines
      change a ≤ pb.sub.lower ∧ pb.sub.upper ≤ b at hRef
      have hlo : pb.sub.lower = a := by
        by_cases hgt : a < pb.sub.lower
        · exfalso
          have h2 : pb.sub.upper - pb.sub.lower < b - a := by
            have h3 := Arithmetic.add_lt_add_left_direct (Arithmetic.neg_lt_neg_direct hgt) pb.sub.upper
            have h4 := Arithmetic.add_le_add_right_direct hRef.2 (-a)
            have hl3 : pb.sub.upper + -pb.sub.lower = pb.sub.upper - pb.sub.lower := by ring1
            have hr3 : pb.sub.upper + -a = pb.sub.upper - a := by ring1
            have hr4 : b + -a = b - a := by ring1
            rw [hl3, hr3] at h3; rw [hr3, hr4] at h4
            exact lt_of_lt_of_le h3 h4
          rw [hw] at h2; exact lt_irrefl _ h2
        · exact Basic.le_antisymm _ _ (le_of_not_gt hgt) hRef.1
      have hhi : pb.sub.upper = b := by
        rw [hlo] at hw
        have h1 := congrArg (fun z => z + a) hw
        have hl : pb.sub.upper - a + a = pb.sub.upper := by ring1
        have hr : b - a + a = b := by ring1
        rw [hl, hr] at h1; exact h1
      exact ⟨hlo, hhi⟩
    have hbIn : pb.sub.Contains b := ⟨hSubEq.1 ▸ hab.le, hSubEq.2 ▸ le_rfl⟩
    have hfb : f.eval b = c := f.eval_grid ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩
    have hf2b : iterateMap f.eval 2 b = a := by
      change f.eval (f.eval b) = a
      rw [hfb]; exact f.eval_grid ⟨2, Nat.lt_succ_self 2⟩
    by_cases hn2 : n = 2
    · subst hn2
      have hAg := pb.agree b hbIn
      have hEvB : pb.branch.eval b = b := by
        calc
          pb.branch.eval b = pb.branch.eval pb.sub.upper := congrArg pb.branch.eval hSubEq.2.symm
          _ = b := hHi
      rw [hEvB, hf2b] at hAg
      exact ne_of_lt hab hAg
    · have h2Lt : 2 < n := by omega0
      have hVis := res.2 b hbIn ⟨2, Nat.lt_succ_of_lt h2Lt⟩
      rw [connectCycleWalk_mid n 2 (by decide) h2Lt] at hVis
      change b ≤ iterateMap f.eval 2 b ∧ iterateMap f.eval 2 b ≤ c at hVis
      rw [hf2b] at hVis
      exact lt_irrefl _ (lt_of_lt_of_le hab hVis.1)
  · change res.1.branch.slope < 0 at hNeg
    rw [hEq1] at hNeg
    exact lt_irrefl _ (hNeg.trans (by decide : (0 : Rational) < 1))

/-- **Exact-`ℚ` Period-Three Theorem for Piecewise-Affine Maps:**
For any rational `a < b < c` and every `n ≥ 1`, `connectThreeCycle a b c hab hbc`
admits a literal rational number `x ∈ ℚ` of exact minimal period `n` with exact
rational multiplier `α ∈ ℚ`. -/
def connectThreeCycle_exactOrbit (a b c : Rational) (hab : a < b) (hbc : b < c)
    (n : Nat) (hn : 0 < n) :
    ExactRatOrbit (connectThreeCycle a b c hab hbc) n := by
  let f := connectThreeCycle a b c hab hbc
  let i0 : Fin f.m := ⟨0, Nat.zero_lt_succ 1⟩
  let i1 : Fin f.m := ⟨1, Nat.lt_succ_self 1⟩
  by_cases hn1 : n = 1
  · subst hn1
    let st := exactPullbackStep f i1 i1 (connectThreeCycle_cover11 a b c hab hbc)
      (f.pieceBounds i1) ⟨le_rfl, le_rfl⟩ (f.pieceWidth_pos i1)
    let pb := st.1
    have hSlopeNe1 : pb.branch.slope ≠ 1 := by
      have hs := connectThreeCycle_slope1_lt_neg_one a b c hab hbc
      have hbr : pb.branch.slope = f.slope i1 := congrArg AffineBranch.slope st.2.1
      rw [hbr]
      exact ne_of_lt (hs.trans (by decide : (-1 : Rational) < 1))
    let fp := exactFixedPointOfLoop pb hSlopeNe1
    exact
      { nPos := by decide
        point := fp.1
        multiplier := pb.branch.slope
        inDomain :=
          ⟨(f.pieceBounds_refines_domain i1).1.trans (pb.refines.1.trans fp.2.1.1),
           (fp.2.1.2.trans pb.refines.2).trans (f.pieceBounds_refines_domain i1).2⟩
        fixed := fp.2.2
        minimal := fun d hd1 hd2 => by omega0 }
  · by_cases hn3 : n = 3
    · subst hn3
      have hfa : f.eval a = b := f.eval_grid ⟨0, Nat.zero_lt_succ 2⟩
      have hfb : f.eval b = c := f.eval_grid ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩
      have hfc : f.eval c = a := f.eval_grid ⟨2, Nat.lt_succ_self 2⟩
      exact
        { nPos := by decide
          point := a
          multiplier := f.slope i0 * f.slope i1 * f.slope i1
          inDomain := ⟨le_rfl, (hab.trans hbc).le⟩
          fixed := by change f.eval (f.eval (f.eval a)) = a; rw [hfa, hfb, hfc]
          minimal := fun d hd1 hd2 => by
            cases d with
            | zero => exact (Nat.lt_irrefl 0 hd1).elim
            | succ d' =>
                cases d' with
                | zero => change f.eval a ≠ a; rw [hfa]; exact ne_of_gt hab
                | succ d'' =>
                    cases d'' with
                    | zero =>
                        change f.eval (f.eval a) ≠ a
                        rw [hfa, hfb]; exact ne_of_gt (hab.trans hbc)
                    | succ _ => omega0 }
    · have hn2 : 2 ≤ n := by omega0
      let res := exactPullbackWalk f n hn (connectCycleWalk n)
        (connectCycleWalk_valid a b c hab hbc n hn2)
      let pb := res.1.castEnds (connectCycleWalk_zero n)
        (congrArg f.pieceBounds (connectCycleWalk_end n))
      have hSlopeNe1 : pb.branch.slope ≠ 1 :=
        pullbackWalk_slope_ne_one_of_connect a b c hab hbc n hn2
      let fp := exactFixedPointOfLoop pb hSlopeNe1
      have hxIn0 : (f.pieceBounds i0).Contains fp.1 :=
        ⟨pb.refines.1.trans fp.2.1.1, fp.2.1.2.trans pb.refines.2⟩
      have hfb : f.eval b = c := f.eval_grid ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩
      have hfc : f.eval c = a := f.eval_grid ⟨2, Nat.lt_succ_self 2⟩
      have hxNeB : fp.1 ≠ b := by
        intro hEq
        by_cases h2 : n = 2
        · subst h2
          have hFix := fp.2.2
          rw [hEq] at hFix
          change f.eval (f.eval b) = b at hFix
          rw [hfb, hfc] at hFix
          exact ne_of_lt hab hFix
        · have h2Lt : 2 < n := by omega0
          have hVis2 := res.2 fp.1 fp.2.1 ⟨2, Nat.lt_succ_of_lt h2Lt⟩
          rw [connectCycleWalk_mid n 2 (by decide) h2Lt, hEq] at hVis2
          change b ≤ f.eval (f.eval b) ∧ f.eval (f.eval b) ≤ c at hVis2
          rw [hfb, hfc] at hVis2
          exact lt_irrefl _ (lt_of_lt_of_le hab hVis2.1)
      have hxLtB : fp.1 < b := lt_of_le_of_ne hxIn0.2 hxNeB
      exact
        { nPos := hn
          point := fp.1
          multiplier := pb.branch.slope
          inDomain := ⟨(f.pieceBounds_refines_domain i0).1.trans hxIn0.1,
                       hxIn0.2.trans (f.pieceBounds_refines_domain i0).2⟩
          fixed := fp.2.2
          minimal := fun d hd1 hd2 hFix => by
            have hVis := res.2 fp.1 fp.2.1 ⟨d, Nat.lt_succ_of_lt hd2⟩
            rw [connectCycleWalk_mid n d hd1 hd2, hFix] at hVis
            exact lt_irrefl _ (lt_of_lt_of_le hxLtB hVis.1) }

/-- **Exact-`ℚ` Sharkovsky Theorem for Connect-the-Dots 3-Cycles:**
For any `n` with `SharkovskyGe 3 n`, produces a literal fraction `x ∈ ℚ` of exact
minimal period `n` and exact rational multiplier `α ∈ ℚ`. -/
def connectThreeCycle_exactSharkovsky (a b c : Rational) (hab : a < b) (hbc : b < c)
    (n : Nat) (hSh : SharkovskyGe 3 n) :
    ExactRatOrbit (connectThreeCycle a b c hab hbc) n :=
  connectThreeCycle_exactOrbit a b c hab hbc n (pos_of_sharkovskyGe hSh)

/-! ### Exact-`ℚ` piecewise-affine horseshoe entropy & finite-horizon Li–Yorke -/

set_option genInjectivity false in
/-- A literal-`ℚ` `(k, delta)`-separated family for a piecewise-affine map `f`. -/
structure PiecewiseSeparatedFamily (f : PiecewiseMap) (k : Nat) (delta : Rational) where
  /-- Positivity of `delta`. -/
  deltaPos : 0 < delta
  /-- Literal rational sample points. -/
  points : List Rational
  /-- Every sample point lies in `f.domain`. -/
  inDomain : ∀ i (hi : i < points.length), f.domain.Contains (points[i]'hi)
  /-- Any two distinct points separate by at least `delta` within time `t ≤ k`. -/
  separated : ∀ i j (hi : i < points.length) (hj : j < points.length), i ≠ j →
    ∃ t : Nat, t ≤ k ∧
      delta ≤ absDiff (iterateMap f.eval t (points[i]'hi)) (iterateMap f.eval t (points[j]'hj))

constructive_injectivity PiecewiseSeparatedFamily

private def fibWalkOf (f : PiecewiseMap) (iA iB : Fin f.m) (k' : Nat)
    (w : List Bool) (hwLen : w.length = k' + 1) : Fin (k' + 2) → Fin f.m :=
  fun s =>
    if h : s.val < k' + 1 then
      if w[s.val]'(by omega0) then iB else iA
    else iB

private theorem noAdjA_no_double_false :
    ∀ (l : List Bool) (idx : Nat) (h1 : idx < l.length) (h2 : idx + 1 < l.length),
      noAdjA l = true → l[idx]'h1 = false → l[idx + 1]'h2 = false → False
  | [], _, h1, _, _, _, _ => (Nat.not_lt_zero _ h1).elim
  | [_], idx, _, h2, _, _, _ => by dsimp only [List.length] at h2; omega0
  | a :: b :: tail, 0, _, _, hA, hf1, hf2 => by
      change a = false at hf1
      change b = false at hf2
      subst hf1; subst hf2
      nomatch hA
  | a :: b :: tail, idx' + 1, h1, h2, hA, hf1, hf2 => by
      have hA' : noAdjA (b :: tail) = true := by
        cases a with
        | true => cases b <;> exact hA
        | false =>
            cases b with
            | false => nomatch hA
            | true => exact hA
      exact noAdjA_no_double_false (b :: tail) idx'
        (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) hA' hf1 hf2

private theorem fibWalkOf_valid (f : PiecewiseMap) (iA iB : Fin f.m)
    (hAB : f.coversPiece iA iB) (hBA : f.coversPiece iB iA) (hBB : f.coversPiece iB iB)
    (k' : Nat) (w : List Bool) (hwLen : w.length = k' + 1) (hAdj : noAdjA w = true)
    (t : Fin (k' + 1)) :
    f.coversPiece (fibWalkOf f iA iB k' w hwLen t.castSucc)
      (fibWalkOf f iA iB k' w hwLen t.succ) := by
  dsimp only [fibWalkOf, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]
  have ht : t.val < k' + 1 := t.isLt
  rw [dite_eq_left ht]
  by_cases ht1 : t.val + 1 < k' + 1
  · rw [dite_eq_left ht1]
    cases hbt : w[t.val]'(by omega0) with
    | true =>
        cases w[t.val + 1]'(by omega0) with
        | true => exact hBB
        | false => exact hBA
    | false =>
        cases hbt1 : w[t.val + 1]'(by omega0) with
        | true => exact hAB
        | false =>
            exact (noAdjA_no_double_false w t.val (by omega0) (by omega0) hAdj hbt hbt1).elim
  · rw [dite_eq_right ht1]
    cases w[t.val]'(by omega0) with
    | true => exact hBB
    | false => exact hAB

private def fibPointOf (f : PiecewiseMap) (iA iB : Fin f.m)
    (hAB : f.coversPiece iA iB) (hBA : f.coversPiece iB iA) (hBB : f.coversPiece iB iB)
    (k' : Nat) (w : List Bool) (hwLen : w.length = k' + 1) (hAdj : noAdjA w = true) : Rational :=
  (exactPullbackWalk f (k' + 1) (Nat.succ_pos k') (fibWalkOf f iA iB k' w hwLen)
    (fibWalkOf_valid f iA iB hAB hBA hBB k' w hwLen hAdj)).1.sub.lower

private def buildFibPts (f : PiecewiseMap) (iA iB : Fin f.m)
    (hAB : f.coversPiece iA iB) (hBA : f.coversPiece iB iA) (hBB : f.coversPiece iB iB)
    (k' : Nat) :
    (l : List (List Bool)) →
    (∀ i (hi : i < l.length), (l[i]'hi).length = k' + 1 ∧ noAdjA (l[i]'hi) = true) →
    List Rational
  | [], _ => []
  | w :: rest, h =>
      let h0 := h 0 (Nat.zero_lt_succ _)
      fibPointOf f iA iB hAB hBA hBB k' w h0.1 h0.2 ::
        buildFibPts f iA iB hAB hBA hBB k' rest (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))

private theorem buildFibPts_length (f : PiecewiseMap) (iA iB : Fin f.m)
    (hAB : f.coversPiece iA iB) (hBA : f.coversPiece iB iA) (hBB : f.coversPiece iB iB)
    (k' : Nat) :
    ∀ (l : List (List Bool))
      (h : ∀ i (hi : i < l.length), (l[i]'hi).length = k' + 1 ∧ noAdjA (l[i]'hi) = true),
      (buildFibPts f iA iB hAB hBA hBB k' l h).length = l.length
  | [], _ => rfl
  | _ :: rest, h =>
      congrArg Nat.succ
        (buildFibPts_length f iA iB hAB hBA hBB k' rest
          (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)))

private theorem buildFibPts_get (f : PiecewiseMap) (iA iB : Fin f.m)
    (hAB : f.coversPiece iA iB) (hBA : f.coversPiece iB iA) (hBB : f.coversPiece iB iB)
    (k' : Nat) :
    ∀ (l : List (List Bool))
      (h : ∀ i (hi : i < l.length), (l[i]'hi).length = k' + 1 ∧ noAdjA (l[i]'hi) = true)
      (i : Nat) (hi : i < l.length),
      (buildFibPts f iA iB hAB hBA hBB k' l h)[i]'(by rw [buildFibPts_length]; exact hi) =
        fibPointOf f iA iB hAB hBA hBB k' (l[i]'hi) (h i hi).1 (h i hi).2
  | [], _, _, hi => (Nat.not_lt_zero _ hi).elim
  | _ :: _, _, 0, _ => rfl
  | _ :: rest, h, i' + 1, hi =>
      buildFibPts_get f iA iB hAB hBA hBB k' rest
        (fun j hj => h (j + 1) (Nat.succ_lt_succ hj)) i' (Nat.lt_of_succ_lt_succ hi)

private theorem exists_diff_of_ne_list :
    ∀ (l1 l2 : List Bool), l1.length = l2.length → l1 ≠ l2 →
      ∃ (t : Nat) (h1 : t < l1.length) (h2 : t < l2.length), l1[t]'h1 ≠ l2[t]'h2
  | [], [], _, hne => (hne rfl).elim
  | [], _ :: _, hlen, _ => nomatch hlen
  | _ :: _, [], hlen, _ => nomatch hlen
  | a :: xs, b :: ys, hlen, hne => by
      by_cases hab : a = b
      · subst hab
        obtain ⟨t, h1, h2, hD⟩ := exists_diff_of_ne_list xs ys (Nat.succ.inj hlen)
          (fun h => hne (congrArg (a :: ·) h))
        exact ⟨t + 1, Nat.succ_lt_succ h1, Nat.succ_lt_succ h2, hD⟩
      · exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, hab⟩

/-- Given two strictly separated pieces `iA, iB` (`gap > 0`) with Fibonacci covering
`iA → iB`, `iB → iA`, `iB → iB`, produces a literal-`ℚ` `(k, gap)`-separated family of
exact cardinality `fib (k + 2)` via exact affine walk pullbacks. -/
def piecewiseFibSeparatedFamily (f : PiecewiseMap) (iA iB : Fin f.m)
    (gap : Rational) (hGap : 0 < gap)
    (hDisj : ∀ {x y : Rational}, (f.pieceBounds iA).Contains x → (f.pieceBounds iB).Contains y →
      gap ≤ absDiff x y)
    (hAB : f.coversPiece iA iB) (hBA : f.coversPiece iB iA) (hBB : f.coversPiece iB iB)
    (k : Nat) : PiecewiseSeparatedFamily f k gap :=
  match k with
  | 0 =>
      let q := f.grid iB.castSucc
      have hqDom : f.domain.Contains q :=
        ⟨(f.pieceBounds_refines_domain iB).1,
         (f.gridStrict iB).le.trans (f.pieceBounds_refines_domain iB).2⟩
      { deltaPos := hGap
        points := [q]
        inDomain := fun i hi => by
          have hi0 : i = 0 := by dsimp only [List.length] at hi; omega0
          subst hi0; exact hqDom
        separated := fun i j hi hj hne =>
          False.elim (hne (by dsimp only [List.length] at hi hj; omega0)) }
  | k' + 1 =>
      let ws := fibWords (k' + 1)
      have hWsValid : ∀ i (hi : i < ws.length),
          (ws[i]'hi).length = k' + 1 ∧ noAdjA (ws[i]'hi) = true :=
        fun i hi => ⟨fibWords_word_length (k' + 1) i hi, fibWords_noAdjA (k' + 1) i hi⟩
      let pts := buildFibPts f iA iB hAB hBA hBB k' ws hWsValid
      have hLen : pts.length = ws.length :=
        buildFibPts_length f iA iB hAB hBA hBB k' ws hWsValid
      { deltaPos := hGap
        points := pts
        inDomain := fun i hi => by
          have hi' : i < ws.length := hLen ▸ hi
          have hEq := buildFibPts_get f iA iB hAB hBA hBB k' ws hWsValid i hi'
          change pts[i]'hi = _ at hEq
          rw [hEq]
          let res := exactPullbackWalk f (k' + 1) (Nat.succ_pos k')
            (fibWalkOf f iA iB k' (ws[i]'hi') (hWsValid i hi').1)
            (fibWalkOf_valid f iA iB hAB hBA hBB k' (ws[i]'hi') (hWsValid i hi').1 (hWsValid i hi').2)
          have h0 := res.2 res.1.sub.lower ⟨le_rfl, res.1.sub.valid⟩ ⟨0, Nat.zero_lt_succ _⟩
          have hRef := f.pieceBounds_refines_domain
            (fibWalkOf f iA iB k' (ws[i]'hi') (hWsValid i hi').1 ⟨0, Nat.zero_lt_succ _⟩)
          exact ⟨hRef.1.trans h0.1, h0.2.trans hRef.2⟩
        separated := fun i j hi hj hne => by
          have hi' : i < ws.length := hLen ▸ hi
          have hj' : j < ws.length := hLen ▸ hj
          have hWne : ws[i]'hi' ≠ ws[j]'hj' := by
            by_cases hlt : i < j
            · exact fibWords_distinct (k' + 1) i j hi' hj' hlt
            · exact fun hEq =>
                fibWords_distinct (k' + 1) j i hj' hi'
                  (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)) hEq.symm
          have hLenI := (hWsValid i hi').1
          have hLenJ := (hWsValid j hj').1
          obtain ⟨t, ht1, ht2, hDiff⟩ :=
            exists_diff_of_ne_list _ _ (hLenI.trans hLenJ.symm) hWne
          have htK : t < k' + 1 := hLenI ▸ ht1
          have hEqI := buildFibPts_get f iA iB hAB hBA hBB k' ws hWsValid i hi'
          have hEqJ := buildFibPts_get f iA iB hAB hBA hBB k' ws hWsValid j hj'
          change pts[i]'hi = _ at hEqI
          change pts[j]'hj = _ at hEqJ
          let resI := exactPullbackWalk f (k' + 1) (Nat.succ_pos k')
            (fibWalkOf f iA iB k' (ws[i]'hi') hLenI)
            (fibWalkOf_valid f iA iB hAB hBA hBB k' (ws[i]'hi') hLenI (hWsValid i hi').2)
          let resJ := exactPullbackWalk f (k' + 1) (Nat.succ_pos k')
            (fibWalkOf f iA iB k' (ws[j]'hj') hLenJ)
            (fibWalkOf_valid f iA iB hAB hBA hBB k' (ws[j]'hj') hLenJ (hWsValid j hj').2)
          have hVisI := resI.2 resI.1.sub.lower ⟨le_rfl, resI.1.sub.valid⟩
            ⟨t, Nat.lt_succ_of_lt htK⟩
          have hVisJ := resJ.2 resJ.1.sub.lower ⟨le_rfl, resJ.1.sub.valid⟩
            ⟨t, Nat.lt_succ_of_lt htK⟩
          change (f.pieceBounds (fibWalkOf f iA iB k' (ws[i]'hi') hLenI ⟨t, _⟩)).Contains
            (iterateMap f.eval t (fibPointOf f iA iB hAB hBA hBB k' (ws[i]'hi') hLenI (hWsValid i hi').2))
            at hVisI
          change (f.pieceBounds (fibWalkOf f iA iB k' (ws[j]'hj') hLenJ ⟨t, _⟩)).Contains
            (iterateMap f.eval t (fibPointOf f iA iB hAB hBA hBB k' (ws[j]'hj') hLenJ (hWsValid j hj').2))
            at hVisJ
          rw [← hEqI] at hVisI; rw [← hEqJ] at hVisJ
          dsimp only [fibWalkOf] at hVisI hVisJ
          rw [dite_eq_left htK] at hVisI hVisJ
          refine ⟨t, htK.le, ?_⟩
          cases hbi : (ws[i]'hi')[t]'ht1 with
          | false =>
              cases hbj : (ws[j]'hj')[t]'ht2 with
              | false => exact (hDiff (hbi.trans hbj.symm)).elim
              | true =>
                  rw [hbi] at hVisI; rw [hbj] at hVisJ
                  exact hDisj hVisI hVisJ
          | true =>
              cases hbj : (ws[j]'hj')[t]'ht2 with
              | false =>
                  rw [hbi] at hVisI; rw [hbj] at hVisJ
                  rw [absDiff_comm]
                  exact hDisj hVisJ hVisI
              | true => exact (hDiff (hbi.trans hbj.symm)).elim }

/-- Exact Fibonacci cardinality for `piecewiseFibSeparatedFamily`. -/
theorem piecewiseFibSeparatedFamily_length (f : PiecewiseMap) (iA iB : Fin f.m)
    (gap : Rational) (hGap : 0 < gap)
    (hDisj : ∀ {x y : Rational}, (f.pieceBounds iA).Contains x → (f.pieceBounds iB).Contains y →
      gap ≤ absDiff x y)
    (hAB : f.coversPiece iA iB) (hBA : f.coversPiece iB iA) (hBB : f.coversPiece iB iB)
    (k : Nat) :
    (piecewiseFibSeparatedFamily f iA iB gap hGap hDisj hAB hBA hBB k).points.length =
      fib (k + 2) := by
  cases k with
  | zero => rfl
  | succ k' =>
      dsimp only [piecewiseFibSeparatedFamily]
      rw [buildFibPts_length, fibWords_length]

/-! ### Finite-horizon literal-`ℚ` Li–Yorke pairs for expanding horseshoes -/

set_option genInjectivity false in
/-- A literal-`ℚ` finite-horizon Li–Yorke pair `(x, y)` for a piecewise-affine map `f`,
alternating between `< eps` proximity and `≥ gap` separation across `horizon` interleaved
stages. -/
structure PiecewiseLiYorkePair (f : PiecewiseMap) (eps gap : Rational) (horizon : Nat) where
  /-- Positivity of `gap`. -/
  gapPos : 0 < gap
  /-- First literal rational point `x ∈ ℚ`. -/
  x : Rational
  /-- Second literal rational point `y ∈ ℚ`. -/
  y : Rational
  /-- `x` lies in `f.domain`. -/
  xInDomain : f.domain.Contains x
  /-- `y` lies in `f.domain`. -/
  yInDomain : f.domain.Contains y
  /-- Stage approach times. -/
  approachTime : Nat → Nat
  /-- Stage divergence times. -/
  divergeTime : Nat → Nat
  /-- Interleaving: `approachTime s < divergeTime s < approachTime (s + 1)`. -/
  interleaved : ∀ s : Nat, approachTime s < divergeTime s ∧ divergeTime s < approachTime (s + 1)
  /-- Proximity `< eps` at every stage `s < horizon`. -/
  proximal : ∀ s : Nat, s < horizon →
    absDiff (iterateMap f.eval (approachTime s) x) (iterateMap f.eval (approachTime s) y) < eps
  /-- Separation `≥ gap` at every stage `s < horizon`. -/
  distal : ∀ s : Nat, s < horizon →
    gap ≤ absDiff (iterateMap f.eval (divergeTime s) x) (iterateMap f.eval (divergeTime s) y)

constructive_injectivity PiecewiseLiYorkePair

private theorem ratAbs_eq (a : Rational) : absDiff a 0 = if a ≤ 0 then -a else a := by
  unfold absDiff
  by_cases h : a ≤ 0
  · rw [ite_eq_left h, ite_eq_left h]; ring1
  · rw [ite_eq_right h, ite_eq_right h]; ring1

private theorem absDiff_zero_mul (a b : Rational) :
    absDiff (a * b) 0 = absDiff a 0 * absDiff b 0 := by
  rw [ratAbs_eq, ratAbs_eq, ratAbs_eq]
  by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0
  · rw [ite_eq_left ha, ite_eq_left hb]
    have hnn : 0 ≤ a * b := by
      have ha' : 0 ≤ -a := by
        have h := Arithmetic.neg_le_neg_direct ha; have hr : -(0 : Rational) = 0 := by ring1
        rw [hr] at h; exact h
      have hb' : 0 ≤ -b := by
        have h := Arithmetic.neg_le_neg_direct hb; have hr : -(0 : Rational) = 0 := by ring1
        rw [hr] at h; exact h
      have hm := Arithmetic.mul_nonneg_direct ha' hb'
      have heq : -a * -b = a * b := by ring1
      rw [heq] at hm; exact hm
    by_cases hab : a * b ≤ 0
    · rw [ite_eq_left hab]
      have h0 : a * b = 0 := Basic.le_antisymm _ _ hab hnn
      have h1 : -a * -b = a * b := by ring1
      rw [h1, h0]; ring1
    · rw [ite_eq_right hab]; ring1
  · rw [ite_eq_left ha, ite_eq_right hb]
    have hbp : 0 < b := lt_of_not_ge hb
    have hnp : a * b ≤ 0 := by
      have h := Arithmetic.mul_le_mul_of_nonneg_right_direct ha hbp.le
      have hr : (0 : Rational) * b = 0 := by ring1
      rw [hr] at h; exact h
    rw [ite_eq_left hnp]; ring1
  · rw [ite_eq_right ha, ite_eq_left hb]
    have hap : 0 < a := lt_of_not_ge ha
    have hnp : a * b ≤ 0 := by
      have h := Arithmetic.mul_le_mul_of_nonneg_left_direct hb hap.le
      have hr : a * (0 : Rational) = 0 := by ring1
      rw [hr] at h; exact h
    rw [ite_eq_left hnp]; ring1
  · rw [ite_eq_right ha, ite_eq_right hb]
    have hpos : 0 < a * b := Arithmetic.mul_pos_direct (lt_of_not_ge ha) (lt_of_not_ge hb)
    rw [ite_eq_right (not_le_of_gt hpos)]

private theorem absDiff_piece_eval_eq (f : PiecewiseMap) (i : Fin f.m)
    {u v : Rational} (hu : (f.pieceBounds i).Contains u) (hv : (f.pieceBounds i).Contains v) :
    absDiff (f.eval u) (f.eval v) = absDiff (f.slope i) 0 * absDiff u v := by
  rw [f.eval_eq_pieceEval i hu, f.eval_eq_pieceEval i hv]
  unfold pieceEval
  rw [absDiff_add_right, ratAbs_eq]
  by_cases hs : f.slope i ≤ 0
  · rw [ite_eq_left hs, absDiff_neg_mul_eq hs]
  · rw [ite_eq_right hs, absDiff_mul_eq (lt_of_not_ge hs).le]

private theorem absDiff_slope_mul_width (f : PiecewiseMap) (i : Fin f.m) :
    absDiff (f.slope i) 0 * (f.pieceBounds i).width =
      absDiff (f.val i.castSucc) (f.val i.succ) := by
  have hL : (f.pieceBounds i).Contains (f.grid i.castSucc) := ⟨le_rfl, (f.gridStrict i).le⟩
  have hR : (f.pieceBounds i).Contains (f.grid i.succ) := ⟨(f.gridStrict i).le, le_rfl⟩
  have h := absDiff_piece_eval_eq f i hL hR
  rw [f.eval_grid i.castSucc, f.eval_grid i.succ] at h
  have hw : absDiff (f.grid i.castSucc) (f.grid i.succ) = (f.pieceBounds i).width := by
    unfold absDiff Interval.Bounds.width pieceBounds
    rw [ite_eq_left (f.gridStrict i).le]
  rw [hw] at h
  exact h.symm

private theorem width_le_absDiff_slope_of_covers (f : PiecewiseMap) {i j : Fin f.m}
    (hCov : f.coversPiece i j) :
    (f.pieceBounds j).width ≤ absDiff (f.slope i) 0 * (f.pieceBounds i).width := by
  rw [absDiff_slope_mul_width]
  have hMinMax : max (f.val i.castSucc) (f.val i.succ) - min (f.val i.castSucc) (f.val i.succ) =
      absDiff (f.val i.castSucc) (f.val i.succ) := by
    unfold absDiff
    by_cases h : f.val i.castSucc ≤ f.val i.succ
    · rw [ite_eq_left h, Basic.max_eq_right h, Basic.min_eq_left h]
    · have hge : f.val i.succ ≤ f.val i.castSucc := le_of_not_ge h
      rw [ite_eq_right h, Basic.max_eq_left hge, Basic.min_eq_right hge]
  rw [← hMinMax]
  unfold Interval.Bounds.width pieceBounds
  exact Arithmetic.add_le_add_direct hCov.2 (Arithmetic.neg_le_neg_direct hCov.1)

private theorem disjoint_pieces_order (f : PiecewiseMap) {iA iB : Fin f.m}
    {gap : Rational} (hGap : 0 < gap)
    (hDisj : ∀ {x y : Rational}, (f.pieceBounds iA).Contains x → (f.pieceBounds iB).Contains y →
      gap ≤ absDiff x y) :
    f.grid iA.succ + gap ≤ f.grid iB.castSucc ∨ f.grid iB.succ + gap ≤ f.grid iA.castSucc := by
  have hA1 : (f.pieceBounds iA).Contains (f.grid iA.succ) := ⟨(f.gridStrict iA).le, le_rfl⟩
  have hB0 : (f.pieceBounds iB).Contains (f.grid iB.castSucc) := ⟨le_rfl, (f.gridStrict iB).le⟩
  have hA0 : (f.pieceBounds iA).Contains (f.grid iA.castSucc) := ⟨le_rfl, (f.gridStrict iA).le⟩
  have hB1 : (f.pieceBounds iB).Contains (f.grid iB.succ) := ⟨(f.gridStrict iB).le, le_rfl⟩
  by_cases hAB : f.grid iA.succ ≤ f.grid iB.castSucc
  · left
    have hd := hDisj hA1 hB0
    unfold absDiff at hd; rw [ite_eq_left hAB] at hd
    have h := Arithmetic.add_le_add_direct (le_refl (f.grid iA.succ)) hd
    have hr : f.grid iA.succ + (f.grid iB.castSucc - f.grid iA.succ) = f.grid iB.castSucc := by ring1
    rw [hr] at h; exact h
  · right
    have hB0LtA1 : f.grid iB.castSucc < f.grid iA.succ := lt_of_not_ge hAB
    have hBA : f.grid iB.succ ≤ f.grid iA.castSucc := by
      by_cases hle : f.grid iB.succ ≤ f.grid iA.castSucc
      · exact hle
      · exfalso
        have hA0LtB1 : f.grid iA.castSucc < f.grid iB.succ := lt_of_not_ge hle
        let m := max (f.grid iA.castSucc) (f.grid iB.castSucc)
        have hmA : (f.pieceBounds iA).Contains m :=
          ⟨Basic.le_max_left _ _, Basic.max_le (f.gridStrict iA).le hB0LtA1.le⟩
        have hmB : (f.pieceBounds iB).Contains m :=
          ⟨Basic.le_max_right _ _, Basic.max_le hA0LtB1.le (f.gridStrict iB).le⟩
        have hd := hDisj hmA hmB
        have h0 : absDiff m m = 0 := by unfold absDiff; rw [ite_eq_left le_rfl]; ring1
        rw [h0] at hd
        exact lt_irrefl 0 (lt_of_lt_of_le hGap hd)
    have hd := hDisj hA0 hB1
    rw [absDiff_comm] at hd
    unfold absDiff at hd; rw [ite_eq_left hBA] at hd
    have h := Arithmetic.add_le_add_direct (le_refl (f.grid iB.succ)) hd
    have hr : f.grid iB.succ + (f.grid iA.castSucc - f.grid iB.succ) = f.grid iA.castSucc := by ring1
    rw [hr] at h; exact h

/-- Automatic expansion of `iB`: covering both `iA` and `iB` when they are separated by `gap > 0`
automatically forces `(wA + gap + wB) ≤ |slope iB| * wB` (hence `|slope iB| ≥ 1 + (wA + gap)/wB > 1`). -/
private theorem fib_slopeB_mul_width_ge (f : PiecewiseMap) {iA iB : Fin f.m}
    {gap : Rational} (hGap : 0 < gap)
    (hDisj : ∀ {x y : Rational}, (f.pieceBounds iA).Contains x → (f.pieceBounds iB).Contains y →
      gap ≤ absDiff x y)
    (hBA : f.coversPiece iB iA) (hBB : f.coversPiece iB iB) :
    (f.pieceBounds iA).width + gap + (f.pieceBounds iB).width ≤
      absDiff (f.slope iB) 0 * (f.pieceBounds iB).width := by
  rw [absDiff_slope_mul_width]
  have hMinMax : max (f.val iB.castSucc) (f.val iB.succ) - min (f.val iB.castSucc) (f.val iB.succ) =
      absDiff (f.val iB.castSucc) (f.val iB.succ) := by
    unfold absDiff
    by_cases h : f.val iB.castSucc ≤ f.val iB.succ
    · rw [ite_eq_left h, Basic.max_eq_right h, Basic.min_eq_left h]
    · have hge : f.val iB.succ ≤ f.val iB.castSucc := le_of_not_ge h
      rw [ite_eq_right h, Basic.max_eq_left hge, Basic.min_eq_right hge]
  rw [← hMinMax]
  rcases disjoint_pieces_order f hGap hDisj with hLeft | hRight
  · have hSpan : (f.pieceBounds iA).width + gap + (f.pieceBounds iB).width ≤
        f.grid iB.succ - f.grid iA.castSucc := by
      unfold Interval.Bounds.width pieceBounds
      have h := Arithmetic.add_le_add_right_direct hLeft (f.grid iB.succ - f.grid iA.castSucc - f.grid iB.castSucc)
      have hl : f.grid iA.succ + gap + (f.grid iB.succ - f.grid iA.castSucc - f.grid iB.castSucc) =
          (f.grid iA.succ - f.grid iA.castSucc) + gap + (f.grid iB.succ - f.grid iB.castSucc) := by ring1
      have hr : f.grid iB.castSucc + (f.grid iB.succ - f.grid iA.castSucc - f.grid iB.castSucc) =
          f.grid iB.succ - f.grid iA.castSucc := by ring1
      rw [hl, hr] at h; exact h
    exact hSpan.trans (Arithmetic.add_le_add_direct hBB.2 (Arithmetic.neg_le_neg_direct hBA.1))
  · have hSpan : (f.pieceBounds iA).width + gap + (f.pieceBounds iB).width ≤
        f.grid iA.succ - f.grid iB.castSucc := by
      unfold Interval.Bounds.width pieceBounds
      have h := Arithmetic.add_le_add_right_direct hRight (f.grid iA.succ - f.grid iB.castSucc - f.grid iA.castSucc)
      have hl : f.grid iB.succ + gap + (f.grid iA.succ - f.grid iB.castSucc - f.grid iA.castSucc) =
          (f.grid iA.succ - f.grid iA.castSucc) + gap + (f.grid iB.succ - f.grid iB.castSucc) := by ring1
      have hr : f.grid iA.castSucc + (f.grid iA.succ - f.grid iB.castSucc - f.grid iA.castSucc) =
          f.grid iA.succ - f.grid iB.castSucc := by ring1
      rw [hl, hr] at h; exact h
    exact hSpan.trans (Arithmetic.add_le_add_direct hBA.2 (Arithmetic.neg_le_neg_direct hBB.1))

private theorem bernoulli_rat {d : Rational} (hd : 0 ≤ d) :
    ∀ k : Nat, 1 + (k : Rational) * d ≤ (1 + d) ^ k
  | 0 => by
      have hl : (1 : Rational) + (0 : Nat) * d = 1 := by
        change (1 : Rational) + 0 * d = 1; ring1
      have hr : (1 + d) ^ 0 = 1 := rfl
      rw [hl, hr]
  | k + 1 => by
      have ih := bernoulli_rat hd k
      have h1d : 0 ≤ 1 + d := by
        have h := Arithmetic.add_le_add_direct (by decide : (0 : Rational) ≤ 1) hd
        have hl : (0 : Rational) + 0 = 0 := by ring1
        rw [hl] at h; exact h
      have hmul := Arithmetic.mul_le_mul_of_nonneg_right_direct ih h1d
      have hpow : (1 + d) ^ (k + 1) = (1 + d) ^ k * (1 + d) := rfl
      rw [← hpow] at hmul
      have hkd : 0 ≤ (k : Rational) * d ^ 2 :=
        Arithmetic.mul_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le k))
          (Arithmetic.sq_nonneg_direct d)
      have hNat : ((k + 1 : Nat) : Rational) = (k : Rational) + 1 := by
        rw [Fraction.Cast.natCast_eq_fromInt, Fraction.Cast.natCast_eq_fromInt]
        have h1 : (1 : Rational) = Fraction.Cast.fromInt 1 := rfl
        rw [h1, Fraction.Cast.add_fromInt]
        rfl
      have hStep : 1 + ((k + 1 : Nat) : Rational) * d ≤ (1 + (k : Rational) * d) * (1 + d) := by
        rw [hNat]
        have h := Arithmetic.add_le_add_direct (le_refl (1 + ((k : Rational) + 1) * d)) hkd
        have hl : 1 + ((k : Rational) + 1) * d + 0 = 1 + ((k : Rational) + 1) * d := by ring1
        have hr : 1 + ((k : Rational) + 1) * d + (k : Rational) * d ^ 2 =
            (1 + (k : Rational) * d) * (1 + d) := by ring1
        rw [hl, hr] at h; exact h
      exact hStep.trans hmul

private theorem rat_one_pow : ∀ k : Nat, (1 : Rational) ^ k = 1
  | 0 => rfl
  | k + 1 => by
      have hp : (1 : Rational) ^ (k + 1) = (1 : Rational) ^ k * 1 := rfl
      rw [hp, rat_one_pow k]; ring1

private theorem rat_pow_mul (a : Rational) (m : Nat) :
    ∀ k : Nat, (a ^ m) ^ k = a ^ (m * k)
  | 0 => by rw [Nat.mul_zero]; rfl
  | k + 1 => by
      have h1 : (a ^ m) ^ (k + 1) = (a ^ m) ^ k * a ^ m := rfl
      rw [h1, rat_pow_mul a m k]
      have hAdd : ∀ x y : Nat, a ^ x * a ^ y = a ^ (x + y) := by
        intro x y
        induction y with
        | zero =>
            have h0 : a ^ 0 = 1 := rfl
            rw [h0, Nat.add_zero]; ring1
        | succ y' ihy =>
            have hpy : a ^ (y' + 1) = a ^ y' * a := rfl
            have hpx : a ^ (x + (y' + 1)) = a ^ (x + y') * a := rfl
            rw [hpy, hpx, ← ihy]; ring1
      rw [hAdd (m * k) m, Nat.mul_succ]

private theorem piece_iter_expand (f : PiecewiseMap) (iB : Fin f.m) :
    ∀ (L : Nat) (u v : Rational),
      (∀ r : Nat, r ≤ L →
        (f.pieceBounds iB).Contains (iterateMap f.eval r u) ∧
        (f.pieceBounds iB).Contains (iterateMap f.eval r v)) →
      absDiff (f.slope iB) 0 ^ L * absDiff u v =
        absDiff (iterateMap f.eval L u) (iterateMap f.eval L v)
  | 0, u, v, _ => by
      have h1 : absDiff (f.slope iB) 0 ^ 0 * absDiff u v = absDiff u v := by ring1
      rw [h1]; rfl
  | L + 1, u, v, hStay => by
      have hPrev := piece_iter_expand f iB L u v (fun r hr => hStay r (Nat.le_succ_of_le hr))
      have hStep := absDiff_piece_eval_eq f iB
        (hStay L (Nat.le_succ L)).1 (hStay L (Nat.le_succ L)).2
      have hNextU : f.eval (iterateMap f.eval L u) = iterateMap f.eval (L + 1) u := by
        rw [iterateMap_add f.eval L 1 u]; rfl
      have hNextV : f.eval (iterateMap f.eval L v) = iterateMap f.eval (L + 1) v := by
        rw [iterateMap_add f.eval L 1 v]; rfl
      rw [hNextU, hNextV] at hStep
      rw [hStep, ← hPrev]
      have hp : absDiff (f.slope iB) 0 ^ (L + 1) = absDiff (f.slope iB) 0 ^ L * absDiff (f.slope iB) 0 := rfl
      rw [hp]; ring1

/-- Alternating Li–Yorke walk `wX`: stays in `iB` for `L + 1` steps (`0..L`), visits `iA`
at step `L + 1`, repeating across `horizon` stages of length `L + 2`, ending in `iB`. -/
private def liYorkeWalkX (f : PiecewiseMap) (iA iB : Fin f.m) (L horizon : Nat)
    (s : Fin (horizon * (L + 2) + 1)) : Fin f.m :=
  if s.val < horizon * (L + 2) ∧ s.val % (L + 2) = L + 1 then iA else iB

private theorem liYorkeWalkX_valid (f : PiecewiseMap) (iA iB : Fin f.m)
    (hAB : f.coversPiece iA iB) (hBA : f.coversPiece iB iA) (hBB : f.coversPiece iB iB)
    (L horizon : Nat) (t : Fin (horizon * (L + 2))) :
    f.coversPiece (liYorkeWalkX f iA iB L horizon t.castSucc)
      (liYorkeWalkX f iA iB L horizon t.succ) := by
  unfold liYorkeWalkX
  have htLt : t.val < horizon * (L + 2) := t.isLt
  by_cases h1 : t.val < horizon * (L + 2) ∧ t.val % (L + 2) = L + 1
  · have h2 : ¬ (t.val + 1 < horizon * (L + 2) ∧ (t.val + 1) % (L + 2) = L + 1) := by
      intro ⟨_, hmod⟩
      have hnext : (t.val + 1) % (L + 2) = 0 := by
        have h := h1.2
        have hdiv : (t.val + 1) % (L + 2) = (t.val % (L + 2) + 1 % (L + 2)) % (L + 2) :=
          Nat.add_mod t.val 1 (L + 2)
        have h1mod : 1 % (L + 2) = 1 := Nat.mod_eq_of_lt (by omega0)
        rw [h, h1mod] at hdiv
        have hself : (L + 1 + 1) % (L + 2) = 0 := by
          have : L + 1 + 1 = L + 2 := by omega0
          rw [this]; exact Nat.mod_self (L + 2)
        rw [hdiv, hself]
      omega0
    change f.coversPiece
      (if t.val < horizon * (L + 2) ∧ t.val % (L + 2) = L + 1 then iA else iB)
      (if t.val + 1 < horizon * (L + 2) ∧ (t.val + 1) % (L + 2) = L + 1 then iA else iB)
    rw [ite_eq_left h1, ite_eq_right h2]
    exact hAB
  · change f.coversPiece
      (if t.val < horizon * (L + 2) ∧ t.val % (L + 2) = L + 1 then iA else iB)
      (if t.val + 1 < horizon * (L + 2) ∧ (t.val + 1) % (L + 2) = L + 1 then iA else iB)
    rw [ite_eq_right h1]
    by_cases h2 : t.val + 1 < horizon * (L + 2) ∧ (t.val + 1) % (L + 2) = L + 1
    · rw [ite_eq_left h2]; exact hBA
    · rw [ite_eq_right h2]; exact hBB

/-- **Finite-Horizon Literal-`ℚ` Li–Yorke Theorem for Disjoint Piecewise-Affine Horseshoes:**
Given ANY disjoint pieces `iA, iB` (`gap > 0`) with `iA → iB`, `iB → iA`, `iB → iB`
(with NO slope hypothesis — `|slope iB| > 1` is forced automatically by covering + disjointness!),
produces literal fractions `x, y ∈ ℚ` alternating between `< eps` proximity and `≥ gap`
separation across `horizon` interleaved stages. -/
def piecewiseFiniteHorizonLiYorke (f : PiecewiseMap) (iA iB : Fin f.m)
    (gap : Rational) (hGap : 0 < gap)
    (hDisj : ∀ {x y : Rational}, (f.pieceBounds iA).Contains x → (f.pieceBounds iB).Contains y →
      gap ≤ absDiff x y)
    (hAB : f.coversPiece iA iB) (hBA : f.coversPiece iB iA) (hBB : f.coversPiece iB iB)
    (eps : Rational) (hEps : 0 < eps) (horizon : Nat) :
    PiecewiseLiYorkePair f eps gap horizon :=
  match horizon with
  | 0 =>
      let q := f.grid iB.castSucc
      have hqDom : f.domain.Contains q :=
        ⟨(f.pieceBounds_refines_domain iB).1,
         (f.gridStrict iB).le.trans (f.pieceBounds_refines_domain iB).2⟩
      { gapPos := hGap
        x := q
        y := q
        xInDomain := hqDom
        yInDomain := hqDom
        approachTime := fun s => s * 2
        divergeTime := fun s => s * 2 + 1
        interleaved := fun s => ⟨by omega0, by omega0⟩
        proximal := fun _ hs => (Nat.not_lt_zero _ hs).elim
        distal := fun _ hs => (Nat.not_lt_zero _ hs).elim }
  | h' + 1 =>
      let wB := (f.pieceBounds iB).width
      have hwBpos : 0 < wB := f.pieceWidth_pos iB
      let delta : Rational := gap / wB
      have hDeltaPos : 0 < delta := Field.div_pos_direct hGap hwBpos
      let m : Nat := Rounding.Floor.ceilNat (1 / delta)
      let kPair := bisectionDepth wB eps hEps
      let k := kPair.1
      let L := m * k
      let N := (h' + 1) * (L + 2)
      have hNpos : 0 < N := Nat.mul_pos (Nat.succ_pos h') (Nat.succ_pos (L + 1))
      let wX := liYorkeWalkX f iA iB L (h' + 1)
      let wY : Fin (N + 1) → Fin f.m := fun _ => iB
      let resX := exactPullbackWalk f N hNpos wX
        (liYorkeWalkX_valid f iA iB hAB hBA hBB L (h' + 1))
      let resY := exactPullbackWalk f N hNpos wY (fun _ => hBB)
      let x := resX.1.sub.lower
      let y := resY.1.sub.lower
      have hxSub : resX.1.sub.Contains x := ⟨le_rfl, resX.1.sub.valid⟩
      have hySub : resY.1.sub.Contains y := ⟨le_rfl, resY.1.sub.valid⟩
      have hSlopeGe : 1 + delta ≤ absDiff (f.slope iB) 0 := by
        have hSpan := fib_slopeB_mul_width_ge f hGap hDisj hBA hBB
        have hwApos : 0 < (f.pieceBounds iA).width := f.pieceWidth_pos iA
        have hGapWB : gap + wB ≤ absDiff (f.slope iB) 0 * wB := by
          have h1 := Arithmetic.add_le_add_right_direct hwApos.le (gap + wB)
          have hl : (0 : Rational) + (gap + wB) = gap + wB := by ring1
          have hr : (f.pieceBounds iA).width + (gap + wB) =
              (f.pieceBounds iA).width + gap + wB := by ring1
          rw [hl] at h1; rw [hr] at h1
          exact h1.trans hSpan
        have hMul : (1 + delta) * wB = gap + wB := by
          dsimp only [delta]
          calc
            (1 + gap / wB) * wB = wB + (gap / wB) * wB := by ring1
            _ = wB + gap := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ (ne_of_gt hwBpos)]
            _ = gap + wB := by ring1
        rw [← hMul] at hGapWB
        by_cases hlt : absDiff (f.slope iB) 0 < 1 + delta
        · exfalso
          exact lt_irrefl _ (lt_of_lt_of_le (Arithmetic.mul_lt_mul_of_pos_right_direct hlt hwBpos) hGapWB)
        · exact le_of_not_gt hlt
      have h2LeSm : (2 : Rational) ≤ absDiff (f.slope iB) 0 ^ m := by
        have h1dNn : 0 ≤ 1 + delta := by
          have h := Arithmetic.add_le_add_direct (by decide : (0 : Rational) ≤ 1) hDeltaPos.le
          have hl : (0 : Rational) + 0 = 0 := by ring1
          rw [hl] at h; exact h
        have hInvNn : 0 ≤ 1 / delta := Field.div_nonneg_direct (by decide) hDeltaPos.le
        have hmGe : 1 / delta ≤ (m : Rational) := Rounding.Floor.le_natCast_ceilNat_of_nonneg hInvNn
        have h1LeMd : (1 : Rational) ≤ (m : Rational) * delta := by
          have hm := Arithmetic.mul_le_mul_of_nonneg_right_direct hmGe hDeltaPos.le
          rw [Fraction.Field.div_mul_cancel_of_ne _ _ (ne_of_gt hDeltaPos)] at hm
          exact hm
        have h2LeBern : (2 : Rational) ≤ 1 + (m : Rational) * delta := by
          have h := Arithmetic.add_le_add_direct (le_refl (1 : Rational)) h1LeMd
          have hl : (1 : Rational) + 1 = 2 := by ring1
          rw [hl] at h; exact h
        exact h2LeBern.trans
          ((bernoulli_rat hDeltaPos.le m).trans (Arithmetic.pow_le_pow_direct h1dNn hSlopeGe m))
      have h2kLeSL : (2 : Rational) ^ k ≤ absDiff (f.slope iB) 0 ^ L := by
        have h := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 2) h2LeSm k
        rw [rat_pow_mul] at h
        exact h
      have hSLpos : 0 < absDiff (f.slope iB) 0 ^ L :=
        lt_of_lt_of_le (Arithmetic.pow_pos_direct (by decide : (0 : Rational) < 2) k) h2kLeSL
      { gapPos := hGap
        x := x
        y := y
        xInDomain :=
          ⟨(f.pieceBounds_refines_domain (wX ⟨0, Nat.zero_lt_succ N⟩)).1.trans
              (resX.1.refines.1.trans hxSub.1),
           (hxSub.2.trans resX.1.refines.2).trans
              (f.pieceBounds_refines_domain (wX ⟨0, Nat.zero_lt_succ N⟩)).2⟩
        yInDomain :=
          ⟨(f.pieceBounds_refines_domain iB).1.trans (resY.1.refines.1.trans hySub.1),
           (hySub.2.trans resY.1.refines.2).trans (f.pieceBounds_refines_domain iB).2⟩
        approachTime := fun s => s * (L + 2)
        divergeTime := fun s => s * (L + 2) + L + 1
        interleaved := fun s => by
          have hmul : (s + 1) * (L + 2) = s * (L + 2) + (L + 2) := Nat.succ_mul s (L + 2)
          exact ⟨by omega0, by omega0⟩
        proximal := fun s hs => by
          let base := s * (L + 2)
          have hBaseBound : base + L < N := by
            have hmul : (s + 1) * (L + 2) ≤ (h' + 1) * (L + 2) := Nat.mul_le_mul_right (L + 2) hs
            have hstep : (s + 1) * (L + 2) = base + (L + 2) := Nat.succ_mul s (L + 2)
            omega0
          have hStay : ∀ r : Nat, r ≤ L →
              (f.pieceBounds iB).Contains (iterateMap f.eval r (iterateMap f.eval base x)) ∧
              (f.pieceBounds iB).Contains (iterateMap f.eval r (iterateMap f.eval base y)) := by
            intro r hr
            have hBrLt : base + r < N := by omega0
            have hMod : (base + r) % (L + 2) = r := by
              have hrLt : r < L + 2 := by omega0
              have h1 : (s * (L + 2) + r) % (L + 2) = r % (L + 2) := by
                rw [Nat.add_comm, Nat.add_mul_mod_self_right]
              rw [h1, Nat.mod_eq_of_lt hrLt]
            have hXvis := resX.2 x hxSub ⟨base + r, by omega0⟩
            have hYvis := resY.2 y hySub ⟨base + r, by omega0⟩
            have hwX : wX ⟨base + r, by omega0⟩ = iB := by
              unfold wX liYorkeWalkX
              have hNot : ¬ (base + r < N ∧ (base + r) % (L + 2) = L + 1) := by
                intro ⟨_, hm⟩; rw [hMod] at hm; omega0
              exact ite_eq_right hNot
            rw [hwX] at hXvis
            rw [iterateMap_add] at hXvis hYvis
            exact ⟨hXvis, hYvis⟩
          have hExpEq := piece_iter_expand f iB L
            (iterateMap f.eval base x) (iterateMap f.eval base y) hStay
          have hWidthLe := absDiff_le_width (hStay L (Nat.le_refl L)).1 (hStay L (Nat.le_refl L)).2
          have hLeW : absDiff (f.slope iB) 0 ^ L *
              absDiff (iterateMap f.eval base x) (iterateMap f.eval base y) ≤ wB := by
            rw [hExpEq]; exact hWidthLe
          have hLtEps : absDiff (f.slope iB) 0 ^ L *
              absDiff (iterateMap f.eval base x) (iterateMap f.eval base y) <
              eps * absDiff (f.slope iB) 0 ^ L :=
            lt_of_le_of_lt hLeW (lt_of_lt_of_le kPair.2
              (Arithmetic.mul_le_mul_of_nonneg_left_direct h2kLeSL hEps.le))
          have hComm : absDiff (iterateMap f.eval base x) (iterateMap f.eval base y) *
              absDiff (f.slope iB) 0 ^ L < eps * absDiff (f.slope iB) 0 ^ L := by
            have hl : absDiff (iterateMap f.eval base x) (iterateMap f.eval base y) *
                absDiff (f.slope iB) 0 ^ L =
                absDiff (f.slope iB) 0 ^ L *
                absDiff (iterateMap f.eval base x) (iterateMap f.eval base y) := by ring1
            rw [hl]; exact hLtEps
          exact Arithmetic.lt_of_mul_lt_mul_right_direct hComm hSLpos
        distal := fun s hs => by
          let td := s * (L + 2) + L + 1
          have hTdLt : td < N := by
            have hmul : (s + 1) * (L + 2) ≤ (h' + 1) * (L + 2) := Nat.mul_le_mul_right (L + 2) hs
            have hstep : (s + 1) * (L + 2) = s * (L + 2) + (L + 2) := Nat.succ_mul s (L + 2)
            omega0
          have hTdMod : td % (L + 2) = L + 1 := by
            have h1 : (s * (L + 2) + (L + 1)) % (L + 2) = (L + 1) % (L + 2) := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right]
            have hEq : td = s * (L + 2) + (L + 1) := by omega0
            rw [hEq, h1, Nat.mod_eq_of_lt (by omega0)]
          have hXvis := resX.2 x hxSub ⟨td, by omega0⟩
          have hYvis := resY.2 y hySub ⟨td, by omega0⟩
          have hwX : wX ⟨td, by omega0⟩ = iA := by
            unfold wX liYorkeWalkX
            exact ite_eq_left ⟨hTdLt, hTdMod⟩
          rw [hwX] at hXvis
          exact hDisj hXvis hYvis }

/-! ### General exact-`ℚ` Period-Three Theorem for arbitrary disjoint piecewise-affine maps -/

private theorem exactPullbackWalk_slope_one (f : PiecewiseMap)
    (w : Fin 2 → Fin f.m) (hAdj : ∀ t : Fin 1, f.coversPiece (w t.castSucc) (w t.succ)) :
    (exactPullbackWalk f 1 (Nat.zero_lt_one) w hAdj).1.branch.slope = f.slope (w ⟨0, by decide⟩) := by
  dsimp only [exactPullbackWalk]
  let st := exactPullbackStep f (w ⟨0, by decide⟩) (w ⟨1, by decide⟩) (hAdj ⟨0, by decide⟩)
    (f.pieceBounds (w ⟨1, by decide⟩)) ⟨le_rfl, le_rfl⟩ (f.pieceWidth_pos _)
  have hEq : st.1.branch = f.pieceBranch (w ⟨0, by decide⟩) := st.2.1
  exact congrArg AffineBranch.slope hEq

private theorem ExactBranchPullback.castEnds_branch {f : PiecewiseMap} {n : Nat}
    {i i' : Fin f.m} {J J' : Interval.Bounds}
    (pb : ExactBranchPullback f n i J) (hi : i = i') (hJ : J = J') :
    (pb.castEnds hi hJ).branch = pb.branch := by
  cases hi; cases hJ; rfl

private theorem ExactBranchPullback.castEnds_sub {f : PiecewiseMap} {n : Nat}
    {i i' : Fin f.m} {J J' : Interval.Bounds}
    (pb : ExactBranchPullback f n i J) (hi : i = i') (hJ : J = J') :
    (pb.castEnds hi hJ).sub = pb.sub := by
  cases hi; cases hJ; rfl

private theorem exactPullbackWalk_slope_succ (f : PiecewiseMap) (n : Nat)
    (w : Fin (n + 3) → Fin f.m)
    (hAdj : ∀ t : Fin (n + 2), f.coversPiece (w t.castSucc) (w t.succ)) :
    (exactPullbackWalk f (n + 2) (Nat.succ_pos _) w hAdj).1.branch.slope =
      (exactPullbackWalk f (n + 1) (Nat.succ_pos n) (fun s => w s.succ) (fun t => hAdj t.succ)).1.branch.slope *
        f.slope (w ⟨0, Nat.zero_lt_succ _⟩) := by
  dsimp only [exactPullbackWalk, AffineBranch.comp]
  let tail := exactPullbackWalk f (n + 1) (Nat.succ_pos n) (fun s => w s.succ) (fun t => hAdj t.succ)
  have hEq := (exactPullbackStep f (w ⟨0, Nat.zero_lt_succ _⟩) (w ⟨1, by omega0⟩)
    (hAdj ⟨0, Nat.zero_lt_succ _⟩) tail.1.sub tail.1.refines tail.1.widthPos).2.1
  exact congrArg (fun b : AffineBranch => tail.1.branch.slope * b.slope) hEq

private def fibPeriodWalk (f : PiecewiseMap) (iA iB : Fin f.m) (m : Nat)
    (s : Fin (m + 3)) : Fin f.m :=
  if s.val = 0 ∨ s.val = m + 2 then iA else iB

private theorem fibPeriodWalk_valid (f : PiecewiseMap) (iA iB : Fin f.m)
    (hAB : f.coversPiece iA iB) (hBA : f.coversPiece iB iA) (hBB : f.coversPiece iB iB)
    (m : Nat) (t : Fin (m + 2)) :
    f.coversPiece (fibPeriodWalk f iA iB m t.castSucc) (fibPeriodWalk f iA iB m t.succ) := by
  unfold fibPeriodWalk
  have htLt : t.val < m + 2 := t.isLt
  by_cases h0 : t.val = 0
  · have hL : t.val = 0 ∨ t.val = m + 2 := Or.inl h0
    have hR : ¬ (t.val + 1 = 0 ∨ t.val + 1 = m + 2) := by omega0
    change f.coversPiece (if t.val = 0 ∨ t.val = m + 2 then iA else iB)
      (if t.val + 1 = 0 ∨ t.val + 1 = m + 2 then iA else iB)
    rw [ite_eq_left hL, ite_eq_right hR]; exact hAB
  · have hL : ¬ (t.val = 0 ∨ t.val = m + 2) := by omega0
    change f.coversPiece (if t.val = 0 ∨ t.val = m + 2 then iA else iB)
      (if t.val + 1 = 0 ∨ t.val + 1 = m + 2 then iA else iB)
    rw [ite_eq_right hL]
    by_cases hLast : t.val + 1 = m + 2
    · rw [ite_eq_left (Or.inr hLast)]; exact hBA
    · rw [ite_eq_right (by omega0)]; exact hBB

private theorem tailBWalk_slope (f : PiecewiseMap) (iA iB : Fin f.m)
    (hBA : f.coversPiece iB iA) (hBB : f.coversPiece iB iB) :
    ∀ (k : Nat) (w : Fin (k + 2) → Fin f.m)
      (hAdj : ∀ t : Fin (k + 1), f.coversPiece (w t.castSucc) (w t.succ))
      (_hB : ∀ s : Fin (k + 2), s.val < k + 1 → w s = iB),
      (exactPullbackWalk f (k + 1) (Nat.succ_pos k) w hAdj).1.branch.slope =
        f.slope iB ^ (k + 1)
  | 0, w, hAdj, hB => by
      rw [exactPullbackWalk_slope_one f w hAdj, hB ⟨0, by decide⟩ (by decide)]
      ring1
  | k + 1, w, hAdj, hB => by
      rw [exactPullbackWalk_slope_succ f k w hAdj]
      have ih := tailBWalk_slope f iA iB hBA hBB k (fun s => w s.succ) (fun t => hAdj t.succ)
        (fun s hs => hB s.succ (by have := s.isLt; dsimp only [Fin.succ]; omega0))
      rw [ih, hB ⟨0, Nat.zero_lt_succ _⟩ (Nat.zero_lt_succ _)]
      rfl

/-- **General Exact-`ℚ` Period-Three Theorem for Arbitrary Piecewise-Affine Maps:**
Given ANY `PiecewiseMap f` and ANY two disjoint pieces `iA, iB` (`gap > 0`, `hDisj`) with
`iA → iB`, `iB → iA`, `iB → iB` (with ZERO slope hypotheses!), constructs an exact
literal-`ℚ` periodic orbit `ExactRatOrbit f n` for EVERY positive period `n ≥ 1`
(automatically repelling with `|multiplier| > 1`). -/
def piecewise_periodThree_exact (f : PiecewiseMap) (iA iB : Fin f.m)
    (gap : Rational) (hGap : 0 < gap)
    (hDisj : ∀ {x y : Rational}, (f.pieceBounds iA).Contains x → (f.pieceBounds iB).Contains y →
      gap ≤ absDiff x y)
    (hAB : f.coversPiece iA iB) (hBA : f.coversPiece iB iA) (hBB : f.coversPiece iB iB)
    (n : Nat) (hn : 0 < n) : ExactRatOrbit f n := by
  have hwApos : 0 < (f.pieceBounds iA).width := f.pieceWidth_pos iA
  have hwBpos : 0 < (f.pieceBounds iB).width := f.pieceWidth_pos iB
  have hSlopeBGt1 : 1 < absDiff (f.slope iB) 0 := by
    have hSpan := fib_slopeB_mul_width_ge f hGap hDisj hBA hBB
    have hGt : (f.pieceBounds iB).width <
        (f.pieceBounds iA).width + gap + (f.pieceBounds iB).width := by
      have hpos : 0 < (f.pieceBounds iA).width + gap := by
        have h := Arithmetic.add_lt_add_direct hwApos hGap
        have hl : (0 : Rational) + 0 = 0 := by ring1
        rw [hl] at h; exact h
      have h := Arithmetic.add_lt_add_right_direct hpos (f.pieceBounds iB).width
      have hl : (0 : Rational) + (f.pieceBounds iB).width = (f.pieceBounds iB).width := by ring1
      rw [hl] at h; exact h
    have hLtMul : 1 * (f.pieceBounds iB).width < absDiff (f.slope iB) 0 * (f.pieceBounds iB).width := by
      have hl : (1 : Rational) * (f.pieceBounds iB).width = (f.pieceBounds iB).width := by ring1
      rw [hl]; exact lt_of_lt_of_le hGt hSpan
    exact Arithmetic.lt_of_mul_lt_mul_right_direct hLtMul hwBpos
  have hProdGt1 : 1 < absDiff (f.slope iA) 0 * absDiff (f.slope iB) 0 := by
    have hA := width_le_absDiff_slope_of_covers f hAB
    have hB := fib_slopeB_mul_width_ge f hGap hDisj hBA hBB
    have hMul : (f.pieceBounds iA).width * (f.pieceBounds iB).width <
        (absDiff (f.slope iA) 0 * absDiff (f.slope iB) 0) *
          ((f.pieceBounds iA).width * (f.pieceBounds iB).width) := by
      have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hA (absDiff_nonneg (f.slope iB) 0)
      have h2 := Arithmetic.mul_le_mul_of_nonneg_right_direct h1 hwBpos.le
      have hL : (f.pieceBounds iB).width * absDiff (f.slope iB) 0 * (f.pieceBounds iB).width =
          (absDiff (f.slope iB) 0 * (f.pieceBounds iB).width) * (f.pieceBounds iB).width := by ring1
      have hR : absDiff (f.slope iA) 0 * (f.pieceBounds iA).width * absDiff (f.slope iB) 0 *
          (f.pieceBounds iB).width =
          (absDiff (f.slope iA) 0 * absDiff (f.slope iB) 0) *
            ((f.pieceBounds iA).width * (f.pieceBounds iB).width) := by ring1
      rw [hL, hR] at h2
      have h3 := Arithmetic.mul_le_mul_of_nonneg_right_direct hB hwBpos.le
      have h4 : (f.pieceBounds iA).width <
          (f.pieceBounds iA).width + gap + (f.pieceBounds iB).width := by
        have hpos : 0 < gap + (f.pieceBounds iB).width := by
          have h := Arithmetic.add_lt_add_direct hGap hwBpos
          have hl : (0 : Rational) + 0 = 0 := by ring1
          rw [hl] at h; exact h
        have h := Arithmetic.add_lt_add_right_direct hpos (f.pieceBounds iA).width
        have hl : (0 : Rational) + (f.pieceBounds iA).width = (f.pieceBounds iA).width := by ring1
        have hr : (gap + (f.pieceBounds iB).width) + (f.pieceBounds iA).width =
            (f.pieceBounds iA).width + gap + (f.pieceBounds iB).width := by ring1
        rw [hl, hr] at h; exact h
      have h5 := Arithmetic.mul_lt_mul_of_pos_right_direct h4 hwBpos
      exact lt_of_lt_of_le h5 (h3.trans h2)
    have hABpos : 0 < (f.pieceBounds iA).width * (f.pieceBounds iB).width :=
      Arithmetic.mul_pos_direct hwApos hwBpos
    have hMul' : 1 * ((f.pieceBounds iA).width * (f.pieceBounds iB).width) <
        (absDiff (f.slope iA) 0 * absDiff (f.slope iB) 0) *
          ((f.pieceBounds iA).width * (f.pieceBounds iB).width) := by
      have hl : (1 : Rational) * ((f.pieceBounds iA).width * (f.pieceBounds iB).width) =
          (f.pieceBounds iA).width * (f.pieceBounds iB).width := by ring1
      rw [hl]; exact hMul
    exact Arithmetic.lt_of_mul_lt_mul_right_direct hMul' hABpos
  match n, hn with
  | 0, hn => exact (Nat.lt_irrefl 0 hn).elim
  | 1, _ =>
      let w : Fin 2 → Fin f.m := fun _ => iB
      let res := exactPullbackWalk f 1 Nat.zero_lt_one w (fun _ => hBB)
      have hSlopeNe1 : res.1.branch.slope ≠ 1 := by
        intro h1
        have hEq := exactPullbackWalk_slope_one f w (fun _ => hBB)
        change res.1.branch.slope = f.slope iB at hEq
        rw [h1] at hEq
        rw [← hEq] at hSlopeBGt1
        have ha1 : absDiff (1 : Rational) 0 = 1 := by unfold absDiff; rw [ite_eq_right (by decide)]; ring1
        rw [ha1] at hSlopeBGt1
        exact lt_irrefl 1 hSlopeBGt1
      let fp := exactFixedPointOfLoop res.1 hSlopeNe1
      exact
        { nPos := Nat.zero_lt_one
          point := fp.1
          multiplier := res.1.branch.slope
          inDomain :=
            ⟨(f.pieceBounds_refines_domain iB).1.trans (res.1.refines.1.trans fp.2.1.1),
             (fp.2.1.2.trans res.1.refines.2).trans (f.pieceBounds_refines_domain iB).2⟩
          fixed := fp.2.2
          minimal := fun d hd1 hd2 => by omega0 }
  | m + 2, _ =>
      let w := fibPeriodWalk f iA iB m
      let hAdj := fibPeriodWalk_valid f iA iB hAB hBA hBB m
      let res := exactPullbackWalk f (m + 2) (Nat.succ_pos _) w hAdj
      have hw0 : w ⟨0, Nat.zero_lt_succ _⟩ = iA := by
        unfold w fibPeriodWalk; exact ite_eq_left (Or.inl rfl)
      have hwEnd : w ⟨m + 2, Nat.lt_succ_self _⟩ = iA := by
        unfold w fibPeriodWalk; exact ite_eq_left (Or.inr rfl)
      let pbLoop : ExactBranchPullback f (m + 2) iA (f.pieceBounds iA) :=
        res.1.castEnds hw0 (congrArg f.pieceBounds hwEnd)
      have hSlopeEq : pbLoop.branch.slope = f.slope iB ^ (m + 1) * f.slope iA := by
        have hCast : pbLoop.branch = res.1.branch :=
          ExactBranchPullback.castEnds_branch res.1 hw0 (congrArg f.pieceBounds hwEnd)
        rw [hCast]
        have hs := exactPullbackWalk_slope_succ f m w hAdj
        change res.1.branch.slope = _ * f.slope (w ⟨0, Nat.zero_lt_succ _⟩) at hs
        rw [hs, hw0]
        have hTail := tailBWalk_slope f iA iB hBA hBB m (fun s => w s.succ) (fun t => hAdj t.succ)
          (fun s hs => by
            unfold w fibPeriodWalk
            dsimp only [Fin.succ]
            exact ite_eq_right (by omega0))
        rw [hTail]
      have hSlopeNe1 : pbLoop.branch.slope ≠ 1 := by
        intro h1
        have hAbs1 : absDiff pbLoop.branch.slope 0 = 1 := by
          rw [h1]; unfold absDiff; rw [ite_eq_right (by decide)]; ring1
        have hPowAbs : ∀ k : Nat, absDiff (f.slope iB ^ k) 0 = absDiff (f.slope iB) 0 ^ k := by
          intro k
          induction k with
          | zero =>
              have h0 : f.slope iB ^ 0 = 1 := rfl
              have h0' : absDiff (f.slope iB) 0 ^ 0 = 1 := rfl
              rw [h0, h0']; unfold absDiff; rw [ite_eq_right (by decide)]; ring1
          | succ k ih =>
              have hp1 : f.slope iB ^ (k + 1) = f.slope iB ^ k * f.slope iB := rfl
              have hp2 : absDiff (f.slope iB) 0 ^ (k + 1) =
                  absDiff (f.slope iB) 0 ^ k * absDiff (f.slope iB) 0 := rfl
              rw [hp1, hp2, absDiff_zero_mul, ih]
        have hAbsEq : absDiff pbLoop.branch.slope 0 =
            absDiff (f.slope iB) 0 ^ (m + 1) * absDiff (f.slope iA) 0 := by
          rw [hSlopeEq, absDiff_zero_mul, hPowAbs (m + 1)]
        have hBmGe1 : (1 : Rational) ≤ absDiff (f.slope iB) 0 ^ m := by
          have h := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) hSlopeBGt1.le m
          rw [rat_one_pow m] at h; exact h
        have hAbsGt1 : 1 < absDiff pbLoop.branch.slope 0 := by
          rw [hAbsEq]
          have hp : absDiff (f.slope iB) 0 ^ (m + 1) * absDiff (f.slope iA) 0 =
              absDiff (f.slope iB) 0 ^ m * (absDiff (f.slope iA) 0 * absDiff (f.slope iB) 0) := by
            have h1 : absDiff (f.slope iB) 0 ^ (m + 1) =
                absDiff (f.slope iB) 0 ^ m * absDiff (f.slope iB) 0 := rfl
            rw [h1]; ring1
          rw [hp]
          have hProdPos : 0 < absDiff (f.slope iA) 0 * absDiff (f.slope iB) 0 :=
            lt_trans (by decide : (0 : Rational) < 1) hProdGt1
          have hStep := Arithmetic.mul_le_mul_of_nonneg_right_direct hBmGe1 hProdPos.le
          have hl : 1 * (absDiff (f.slope iA) 0 * absDiff (f.slope iB) 0) =
              absDiff (f.slope iA) 0 * absDiff (f.slope iB) 0 := by ring1
          rw [hl] at hStep
          exact lt_of_lt_of_le hProdGt1 hStep
        rw [hAbs1] at hAbsGt1
        exact lt_irrefl 1 hAbsGt1
      let fp := exactFixedPointOfLoop pbLoop hSlopeNe1
      have hSubEq : pbLoop.sub = res.1.sub :=
        ExactBranchPullback.castEnds_sub res.1 hw0 (congrArg f.pieceBounds hwEnd)
      have hxRes : res.1.sub.Contains fp.1 := by rw [← hSubEq]; exact fp.2.1
      exact
        { nPos := Nat.succ_pos _
          point := fp.1
          multiplier := pbLoop.branch.slope
          inDomain :=
            ⟨(f.pieceBounds_refines_domain iA).1.trans (pbLoop.refines.1.trans fp.2.1.1),
             (fp.2.1.2.trans pbLoop.refines.2).trans (f.pieceBounds_refines_domain iA).2⟩
          fixed := fp.2.2
          minimal := fun d hd1 hd2 hFix => by
            have hxA : (f.pieceBounds iA).Contains fp.1 := by
              have h0 := res.2 fp.1 hxRes ⟨0, Nat.zero_lt_succ _⟩
              rw [hw0] at h0; exact h0
            have hxB : (f.pieceBounds iB).Contains (iterateMap f.eval d fp.1) := by
              have hd := res.2 fp.1 hxRes ⟨d, by omega0⟩
              have hwd : w ⟨d, by omega0⟩ = iB := by
                unfold w fibPeriodWalk
                dsimp only
                exact ite_eq_right (by omega0)
              rw [hwd] at hd; exact hd
            rw [hFix] at hxB
            have hGapLe := hDisj hxA hxB
            have h0 : absDiff fp.1 fp.1 = 0 := by unfold absDiff; rw [ite_eq_left le_rfl]; ring1
            rw [h0] at hGapLe
            exact lt_irrefl 0 (lt_of_lt_of_le hGap hGapLe) }

/-! ### Concrete executable examples with periods `1, 2, 3, 4, 5, 6, 7` -/

/-- The canonical connect-the-dots 3-cycle map `0 ↦ 1/2 ↦ 1 ↦ 0` on `[0, 1/2, 1]`. -/
@[expose] def threeCycleMap : PiecewiseMap :=
  connectThreeCycle 0 (1 / 2) 1 (by decide) (by decide)

/-- Exact rational periodic orbit of period `n ≥ 1` for `threeCycleMap`. -/
def threeCycleMap_orbit (n : Nat) (hn : 0 < n) : ExactRatOrbit threeCycleMap n :=
  connectThreeCycle_exactOrbit 0 (1 / 2) 1 (by decide) (by decide) n hn

/-- Exact rational period-1 orbit of `threeCycleMap`. -/
def threeCycleMap_period1 : ExactRatOrbit threeCycleMap 1 := threeCycleMap_orbit 1 (by decide)

/-- Exact rational period-2 orbit of `threeCycleMap`. -/
def threeCycleMap_period2 : ExactRatOrbit threeCycleMap 2 := threeCycleMap_orbit 2 (by decide)

/-- Exact rational period-3 orbit of `threeCycleMap`. -/
def threeCycleMap_period3 : ExactRatOrbit threeCycleMap 3 := threeCycleMap_orbit 3 (by decide)

/-- Exact rational period-4 orbit of `threeCycleMap`. -/
def threeCycleMap_period4 : ExactRatOrbit threeCycleMap 4 := threeCycleMap_orbit 4 (by decide)

/-- Exact rational period-5 orbit of `threeCycleMap`. -/
def threeCycleMap_period5 : ExactRatOrbit threeCycleMap 5 := threeCycleMap_orbit 5 (by decide)

/-- Exact rational period-6 orbit of `threeCycleMap`. -/
def threeCycleMap_period6 : ExactRatOrbit threeCycleMap 6 := threeCycleMap_orbit 6 (by decide)

/-- Exact rational period-7 orbit of `threeCycleMap`. -/
def threeCycleMap_period7 : ExactRatOrbit threeCycleMap 7 := threeCycleMap_orbit 7 (by decide)

/-- The exact rational tent map `T(x) = min(2x, 2 - 2x)` on `[0, 1/2, 1]`. -/
@[expose] def tentMap : PiecewiseMap :=
  { m := 2
    mPos := by decide
    grid := fun k => match k.val with | 0 => 0 | 1 => 1 / 2 | _ => 1
    gridStrict := fun i => by
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero => exact show (0 : Rational) < 1 / 2 by decide
      | succ iv' =>
          cases iv' with
          | zero => exact show (1 / 2 : Rational) < 1 by decide
          | succ _ => omega0
    val := fun k => match k.val with | 0 => 0 | 1 => 1 | _ => 0 }

/-- Every piece of `tentMap` covers every piece of `tentMap`. -/
theorem tentMap_covers (i j : Fin tentMap.m) : tentMap.coversPiece i j := by
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  have hiv2 : iv < 2 := hiv
  have hjv2 : jv < 2 := hjv
  cases iv with
  | zero =>
      cases jv with
      | zero =>
          exact ⟨Basic.min_le_left 0 1,
                 (show (1 / 2 : Rational) ≤ 1 by decide).trans (Basic.le_max_right 0 1)⟩
      | succ jv' =>
          cases jv' with
          | zero =>
              exact ⟨(Basic.min_le_left 0 1).trans (show (0 : Rational) ≤ 1 / 2 by decide),
                     Basic.le_max_right 0 1⟩
          | succ _ => exfalso; omega0
  | succ iv' =>
      cases iv' with
      | zero =>
          cases jv with
          | zero =>
              exact ⟨Basic.min_le_right 1 0,
                     (show (1 / 2 : Rational) ≤ 1 by decide).trans (Basic.le_max_left 1 0)⟩
          | succ jv' =>
              cases jv' with
              | zero =>
                  exact ⟨(Basic.min_le_right 1 0).trans (show (0 : Rational) ≤ 1 / 2 by decide),
                         Basic.le_max_left 1 0⟩
              | succ _ => exfalso; omega0
      | succ _ => exfalso; omega0

/-- Exact rational periodic orbit of period `n ≥ 1` for `tentMap` via the primitive cycle
walk `0 → 1 → … → 1 → 0` (or `2/3` for `n = 1`), with exact multiplier `± 2 ^ n`. -/
def tentMap_orbit (n : Nat) (hn : 0 < n) : ExactRatOrbit tentMap n := by
  by_cases hn1 : n = 1
  · subst hn1
    exact
      { nPos := by decide
        point := 2 / 3
        multiplier := -2
        inDomain := ⟨by decide, by decide⟩
        fixed := by
          have hIn1 : (tentMap.pieceBounds ⟨1, Nat.lt_succ_self 1⟩).Contains (2 / 3) :=
            ⟨show (1 / 2 : Rational) ≤ 2 / 3 by decide, show (2 / 3 : Rational) ≤ 1 by decide⟩
          change tentMap.eval (2 / 3) = 2 / 3
          rw [tentMap.eval_eq_pieceEval ⟨1, Nat.lt_succ_self 1⟩ hIn1]
          decide
        minimal := fun d hd1 hd2 => by omega0 }
  · have hn2 : 2 ≤ n := by omega0
    let i0 : Fin tentMap.m := ⟨0, Nat.zero_lt_succ 1⟩
    let w := connectCycleWalk n
    let res := exactPullbackWalk tentMap n hn w (fun _ => tentMap_covers _ _)
    let pb := res.1.castEnds (connectCycleWalk_zero n)
      (congrArg tentMap.pieceBounds (connectCycleWalk_end n))
    have hT0 : tentMap.eval 0 = 0 := tentMap.eval_grid ⟨0, Nat.zero_lt_succ 2⟩
    have hT1 : tentMap.eval (1 / 2) = 1 := tentMap.eval_grid ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩
    have hT2 : tentMap.eval 1 = 0 := tentMap.eval_grid ⟨2, Nat.lt_succ_self 2⟩
    have hSlopeNe1 : pb.branch.slope ≠ 1 := by
      intro hEq1
      rcases pb.bijEndpoints with ⟨_, hLo, hHi⟩ | ⟨hNeg, _, _⟩
      · have hw : pb.sub.upper - pb.sub.lower = 1 / 2 - 0 := by
          have h1 : pb.branch.eval pb.sub.upper - pb.branch.eval pb.sub.lower = 1 / 2 - 0 := by
            rw [hLo, hHi]; rfl
          unfold AffineBranch.eval at h1
          rw [hEq1] at h1
          have hl : 1 * pb.sub.upper + pb.branch.intercept -
              (1 * pb.sub.lower + pb.branch.intercept) = pb.sub.upper - pb.sub.lower := by ring1
          rw [hl] at h1; exact h1
        have hRef := pb.refines
        change (0 : Rational) ≤ pb.sub.lower ∧ pb.sub.upper ≤ 1 / 2 at hRef
        have hLo0 : pb.sub.lower = 0 := by
          by_cases hgt : (0 : Rational) < pb.sub.lower
          · exfalso
            have h3 := Arithmetic.add_lt_add_left_direct (Arithmetic.neg_lt_neg_direct hgt)
              pb.sub.upper
            have hl3 : pb.sub.upper + -pb.sub.lower = pb.sub.upper - pb.sub.lower := by ring1
            have hr3 : pb.sub.upper + -0 = pb.sub.upper := by ring1
            rw [hl3, hr3, hw] at h3
            have hr : (1 / 2 : Rational) - 0 = 1 / 2 := by ring1
            rw [hr] at h3
            exact lt_irrefl _ (lt_of_lt_of_le h3 hRef.2)
          · exact Basic.le_antisymm _ _ (le_of_not_gt hgt) hRef.1
        have h0In : pb.sub.Contains 0 := ⟨hLo0 ▸ le_rfl, hLo0 ▸ pb.sub.valid⟩
        have h1Lt : 1 < n := by omega0
        have hVis1 := res.2 0 h0In ⟨1, Nat.lt_succ_of_lt h1Lt⟩
        dsimp only [w] at hVis1
        rw [connectCycleWalk_mid n 1 (by decide) h1Lt] at hVis1
        change (1 / 2 : Rational) ≤ tentMap.eval 0 ∧ tentMap.eval 0 ≤ 1 at hVis1
        rw [hT0] at hVis1
        exact lt_irrefl _ (lt_of_lt_of_le (by decide : (0 : Rational) < 1 / 2) hVis1.1)
      · rw [hEq1] at hNeg
        exact lt_irrefl _ (hNeg.trans (by decide : (0 : Rational) < 1))
    let fp := exactFixedPointOfLoop pb hSlopeNe1
    have hxIn0 : (tentMap.pieceBounds i0).Contains fp.1 :=
      ⟨pb.refines.1.trans fp.2.1.1, fp.2.1.2.trans pb.refines.2⟩
    have hxNeHalf : fp.1 ≠ 1 / 2 := by
      intro hEq
      have hFix := fp.2.2
      rw [hEq] at hFix
      have hIterZero : ∀ m : Nat, 2 ≤ m → iterateMap tentMap.eval m (1 / 2) = 0 := by
        intro m hm
        have hRec : ∀ d : Nat, iterateMap tentMap.eval (2 + d) (1 / 2) = 0 := by
          intro d
          induction d with
          | zero => change tentMap.eval (tentMap.eval (1 / 2)) = 0; rw [hT1, hT2]
          | succ d ih =>
              have heq : 2 + (d + 1) = (2 + d) + 1 := by omega0
              rw [heq, iterateMap_add, ih]
              exact hT0
        have heq : 2 + (m - 2) = m := Nat.add_sub_of_le hm
        rw [← heq]; exact hRec (m - 2)
      rw [hIterZero n hn2] at hFix
      exact (by decide : (0 : Rational) ≠ 1 / 2) hFix
    have hxLtHalf : fp.1 < 1 / 2 := lt_of_le_of_ne hxIn0.2 hxNeHalf
    exact
      { nPos := hn
        point := fp.1
        multiplier := pb.branch.slope
        inDomain := ⟨(tentMap.pieceBounds_refines_domain i0).1.trans hxIn0.1,
                     hxIn0.2.trans (tentMap.pieceBounds_refines_domain i0).2⟩
        fixed := fp.2.2
        minimal := fun d hd1 hd2 hFix => by
          have hVis := res.2 fp.1 fp.2.1 ⟨d, Nat.lt_succ_of_lt hd2⟩
          dsimp only [w] at hVis
          rw [connectCycleWalk_mid n d hd1 hd2, hFix] at hVis
          exact lt_irrefl _ (lt_of_lt_of_le hxLtHalf hVis.1) }

/-- Three-piece rational expanding horseshoe on `[0, 1/3, 2/3, 1]` with vertex values
`[1, 0, 1, 0]`: pieces `0 = [0, 1/3]` and `2 = [2/3, 1]` are separated by `1/3`, satisfy
`0 → 2`, `2 → 0`, `2 → 2`, and have slope `-3`. -/
@[expose] def sawtoothMap : PiecewiseMap :=
  { m := 3
    mPos := by decide
    grid := fun k => match k.val with | 0 => 0 | 1 => 1 / 3 | 2 => 2 / 3 | _ => 1
    gridStrict := fun i => by
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero => exact show (0 : Rational) < 1 / 3 by decide
      | succ iv1 =>
          cases iv1 with
          | zero => exact show (1 / 3 : Rational) < 2 / 3 by decide
          | succ iv2 =>
              cases iv2 with
              | zero => exact show (2 / 3 : Rational) < 1 by decide
              | succ _ => omega0
    val := fun k => match k.val with | 0 => 1 | 1 => 0 | 2 => 1 | _ => 0 }

private theorem sawtoothMap_disj {x y : Rational}
    (hx : (sawtoothMap.pieceBounds ⟨0, by decide⟩).Contains x)
    (hy : (sawtoothMap.pieceBounds ⟨2, by decide⟩).Contains y) :
    (1 / 3 : Rational) ≤ absDiff x y := by
  have h1 : x + 1 / 3 ≤ y :=
    (Arithmetic.add_le_add_right_direct hx.2 (1 / 3)).trans
      ((by decide : (1 / 3 : Rational) + 1 / 3 ≤ 2 / 3).trans hy.1)
  have hsub : (1 / 3 : Rational) ≤ y - x := by
    have h := Arithmetic.add_le_add_right_direct h1 (-x)
    have hl : x + 1 / 3 + -x = 1 / 3 := by ring1
    have hr : y + -x = y - x := by ring1
    rw [hl, hr] at h; exact h
  exact hsub.trans (by rw [absDiff_comm]; exact sub_le_absDiff y x)

/-- Literal-rational `(k, 1/3)`-separated family of exact cardinality `fib (k + 2)`
for `sawtoothMap`. -/
def sawtoothMap_separatedFamily (k : Nat) : PiecewiseSeparatedFamily sawtoothMap k (1 / 3) :=
  piecewiseFibSeparatedFamily sawtoothMap ⟨0, by decide⟩ ⟨2, by decide⟩ (1 / 3) (by decide)
    sawtoothMap_disj ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ k

/-- Exact Fibonacci cardinality for `sawtoothMap_separatedFamily k`. -/
theorem sawtoothMap_separatedFamily_length (k : Nat) :
    (sawtoothMap_separatedFamily k).points.length = fib (k + 2) :=
  piecewiseFibSeparatedFamily_length sawtoothMap ⟨0, by decide⟩ ⟨2, by decide⟩ (1 / 3) (by decide)
    sawtoothMap_disj ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ k

/-- Literal-rational finite-horizon Li–Yorke pair `(x, y)` for `sawtoothMap` with
arbitrary proximity `eps > 0`, uniform separation `1/3`, and arbitrary stage `horizon`. -/
def sawtoothMap_finiteHorizonLiYorke (eps : Rational) (hEps : 0 < eps) (horizon : Nat) :
    PiecewiseLiYorkePair sawtoothMap eps (1 / 3) horizon :=
  piecewiseFiniteHorizonLiYorke sawtoothMap ⟨0, by decide⟩ ⟨2, by decide⟩ (1 / 3) (by decide)
    sawtoothMap_disj ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    eps hEps horizon

/-- Exact literal-`ℚ` periodic orbits for `sawtoothMap` of every period `n ≥ 1` via
`piecewise_periodThree_exact`. -/
def sawtoothMap_orbit (n : Nat) (hn : 0 < n) : ExactRatOrbit sawtoothMap n :=
  piecewise_periodThree_exact sawtoothMap ⟨0, by decide⟩ ⟨2, by decide⟩ (1 / 3) (by decide)
    sawtoothMap_disj ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ n hn

end PiecewiseMap

end Purelib.Dynamics.Rational.PiecewiseAffine

end
