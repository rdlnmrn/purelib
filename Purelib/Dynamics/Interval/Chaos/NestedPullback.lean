module

public import Purelib.Dynamics.Interval.Chaos.Schedule
public import Purelib.Dynamics.Interval.Entropy.SeparatedSet
public import Purelib.Dynamics.Interval.Itinerary.Pullback
public import Purelib.Dynamics.Interval.Markov.Graph
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Data.CCL.Name.RealBracket
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.ApproxLe
import Purelib.Approximation.Gaussian.Equivalence.Observation
import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
import Purelib.Approximation.Gaussian.Name.Coherent.RealProjection
import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealComparisonOrder
import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Approximation.Rational.Budget.Dyadic
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Order
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Dense.Rational.Ascending
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Polynomial.Dense.Rational.Map.Gaussian
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Geometric.QuarterRadius

/-!
# Nested contracting pullback towers and productive CCL channels

Constructs productive operationally real `CoherentNamed` channels from nested contracting
rational brackets (`RationalTower`) with exact iterated Horner evaluation agreement and
modulus-of-continuity `ApproxLe` lifting. Also builds the universal `LinkChain` pullback
engine over `RefinedThreeCycle` for EVERY validated three-cycle `Input`.
-/

public section
namespace Purelib.Dynamics.Interval.Chaos

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Bisection
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Iteration
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
open Purelib.Polynomial.Dense.Rational.Map.Gaussian (gaussianPolynomial eval_gaussianPolynomial)
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict WeakThenWeak)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent Equivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Approximation.Rational.Geometric
open Purelib.Dynamics.Interval.EndpointCover
open Purelib.Dynamics.Interval.Itinerary
open Purelib.Dynamics.Interval.Markov
open Purelib.Dynamics.Interval.Entropy (RefinedThreeCycle buildRefinedThreeCycle)

/-! ### Rational arithmetic helpers for nested halving towers -/

/-- Helper: `(2 : Rational)⁻¹ * (2 * z) = z`. -/
theorem half_mul_two (z : Rational) : (2 : Rational)⁻¹ * (2 * z) = z := by
  have h : (2 : Rational)⁻¹ * 2 = 1 := by decide
  calc (2 : Rational)⁻¹ * (2 * z) = ((2 : Rational)⁻¹ * 2) * z := by ring1
    _ = 1 * z := by rw [h]
    _ = z := by ring1

/-- Helper: `0 ≤ a → 0 ≤ b → 0 ≤ a + b`. -/
theorem rat_add_nonneg {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add_direct ha hb
  have e : (0 : Rational) + 0 = 0 := by decide
  rwa [e] at h

/-- Helper: `a ≤ b → c + a ≤ c + b`. -/
theorem rat_add_le_add_left {a b : Rational} (h : a ≤ b) (c : Rational) : c + a ≤ c + b :=
  add_le_add_direct (le_refl c) h

/-- Signed-bounds square inequality: `-b ≤ a → a ≤ b → a ^ 2 ≤ b ^ 2`. -/
theorem sq_le_sq_of_signed {a b : Rational} (hLo : -b ≤ a) (hHi : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have h1 : 0 ≤ b - a := sub_nonneg_direct hHi
  have h2 : 0 ≤ b + a := by
    have h := sub_nonneg_direct hLo
    have e : a - -b = b + a := by ring1
    rwa [e] at h
  have hProd : 0 ≤ (b - a) * (b + a) := mul_nonneg_direct h1 h2
  have e : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by ring1
  rw [e] at hProd
  exact le_of_sub_nonneg_direct hProd

/-- `(a - b) ^ 2 ≤ (I.upper - I.lower) ^ 2` for any `a, b ∈ I`. -/
theorem sq_diff_le_width_sq {I : Bounds} {a b : Rational}
    (ha : I.Contains a) (hb : I.Contains b) :
    (a - b) ^ 2 ≤ (I.upper - I.lower) ^ 2 := by
  have h1 : a - b ≤ I.upper - I.lower := sub_le_sub_direct ha.2 hb.1
  have h2 : -(I.upper - I.lower) ≤ a - b := by
    have h := sub_le_sub_direct ha.1 hb.2
    have e : -(I.upper - I.lower) = I.lower - I.upper := by ring1
    rwa [e]
  exact sq_le_sq_of_signed h2 h1

/-- `((2 : Rational) ^ (k + 1))⁻¹ = ((2 : Rational) ^ k)⁻¹ * (2 : Rational)⁻¹`. -/
theorem inv_two_pow_succ (k : Nat) :
    ((2 : Rational) ^ (k + 1))⁻¹ = ((2 : Rational) ^ k)⁻¹ * (2 : Rational)⁻¹ := by
  rw [pow_succ]
  exact Fraction.Field.inv_mul_direct ((2 : Rational) ^ k) 2

/-- `quarterRadius (w ^ 2) k = (w / (2 : Rational) ^ k) ^ 2`. -/
theorem quarterRadius_sq_eq (w : Rational) : (k : Nat) →
    quarterRadius (w ^ 2) k = (w / (2 : Rational) ^ k) ^ 2
  | 0 => by
    rw [quarterRadius_eq_mul_pow]
    have h1 : ((1 : Rational) / 4) ^ 0 = 1 := rfl
    have h2 : w / (2 : Rational) ^ 0 = w := by
      rw [Fraction.Field.div_eq_mul_inv_direct]
      have hInv : ((2 : Rational) ^ 0)⁻¹ = 1 := by decide
      rw [hInv]; ring1
    rw [h1, h2]; ring1
  | k + 1 => by
    have ih := quarterRadius_sq_eq w k
    rw [quarterRadius_eq_mul_pow] at ih ⊢
    rw [pow_succ, pow_succ]
    have h4 : (1 / 4 : Rational) = (2 : Rational)⁻¹ * (2 : Rational)⁻¹ := by decide
    calc w ^ 2 * ((1 / 4) ^ k * (1 / 4))
        = (w ^ 2 * (1 / 4) ^ k) * (1 / 4) := by ring1
      _ = (w / (2 : Rational) ^ k) ^ 2 * (1 / 4) := by rw [ih]
      _ = (w * ((2 : Rational) ^ k)⁻¹) ^ 2 * ((2 : Rational)⁻¹ * (2 : Rational)⁻¹) := by
          rw [Fraction.Field.div_eq_mul_inv_direct, h4]
      _ = (w * (((2 : Rational) ^ k)⁻¹ * (2 : Rational)⁻¹)) ^ 2 := by ring1
      _ = (w / ((2 : Rational) ^ k * 2)) ^ 2 := by
          rw [Fraction.Field.div_eq_mul_inv_direct, ← pow_succ, inv_two_pow_succ, pow_succ]

/-- `normSq (realPoint a - realPoint b) = (a - b) ^ 2`. -/
theorem normSq_realPoint_sub (a b : Rational) :
    normSq (realPoint a - realPoint b) = (a - b) ^ 2 := by
  change (a - b) ^ 2 + ((0 : Rational) - 0) ^ 2 = (a - b) ^ 2
  ring1

/-- `normSq (realPoint a) = a ^ 2`. -/
theorem normSq_realPoint_eq (a : Rational) : normSq (realPoint a) = a ^ 2 := by
  change a ^ 2 + (0 : Rational) ^ 2 = a ^ 2
  ring1

/-- Every rational `v` satisfies `-(v ^ 2 + 1) ≤ v ∧ v ≤ v ^ 2 + 1`. -/
private theorem abs_le_sq_add_one (v : Rational) : -(v ^ 2 + 1) ≤ v ∧ v ≤ v ^ 2 + 1 := by
  have h1 : 0 ≤ (v - 1) ^ 2 := sq_nonneg_direct (v - 1)
  have h2 : 0 ≤ (v + 1) ^ 2 := sq_nonneg_direct (v + 1)
  have hSqNonneg : 0 ≤ v ^ 2 := sq_nonneg_direct v
  have hPos : (0 : Rational) ≤ 1 := by decide
  refine ⟨?_, ?_⟩
  · have hAdd := add_le_add_direct h2 (add_le_add_direct hSqNonneg hPos)
    have eL : (0 : Rational) + (0 + 0) = 0 := by decide
    have eR : (v + 1) ^ 2 + (v ^ 2 + 1) = 2 * (v + (v ^ 2 + 1)) := by ring1
    rw [eL, eR] at hAdd
    have hHalf := mul_le_mul_of_nonneg_left_direct hAdd (show (0 : Rational) ≤ (2 : Rational)⁻¹ by decide)
    have e1 : (2 : Rational)⁻¹ * 0 = 0 := by decide
    rw [e1, half_mul_two] at hHalf
    have e2 : v + (v ^ 2 + 1) = v - -(v ^ 2 + 1) := by ring1
    rw [e2] at hHalf
    exact le_of_sub_nonneg_direct hHalf
  · have hAdd := add_le_add_direct h1 (add_le_add_direct hSqNonneg hPos)
    have eL : (0 : Rational) + (0 + 0) = 0 := by decide
    have eR : (v - 1) ^ 2 + (v ^ 2 + 1) = 2 * ((v ^ 2 + 1) - v) := by ring1
    rw [eL, eR] at hAdd
    have hHalf := mul_le_mul_of_nonneg_left_direct hAdd (show (0 : Rational) ≤ (2 : Rational)⁻¹ by decide)
    have e1 : (2 : Rational)⁻¹ * 0 = 0 := by decide
    rw [e1, half_mul_two] at hHalf
    exact le_of_sub_nonneg_direct hHalf

/-! ### `RationalTower`: productive operationally real CCL channel from nested rational brackets -/

/-- A nested contracting sequence of closed rational intervals `[u_k, v_k]` halving at every step. -/
structure RationalTower : Type 1 where
  /-- Initial enclosing rational bracket `[u_0, v_0]`. -/
  initial : Bounds
  /-- Stage-`k` rational bracket `[u_k, v_k]`. -/
  bracket : Nat → Bounds
  /-- Stage `0` equals `initial`. -/
  zero_eq : bracket 0 = initial
  /-- Every stage refines the previous stage (`[u_{k+1}, v_{k+1}] ⊆ [u_k, v_k]`). -/
  nested : ∀ k, (bracket (k + 1)).Refines (bracket k)
  /-- Stage `k` has exact width `(initial.upper - initial.lower) / 2 ^ k`. -/
  width_eq : ∀ k, (bracket k).upper - (bracket k).lower =
    (initial.upper - initial.lower) / (2 : Rational) ^ k

constructive_injectivity RationalTower

namespace RationalTower

/-- Regard the exact halving tower as a contracting bracket on its original interval program. -/
@[expose] def realBracket (t : RationalTower) : Data.CCL.Name.RealBracket where
  initial := t.initial
  interval := t.bracket
  startsInside := by rw [t.zero_eq]; exact ⟨le_rfl, le_rfl⟩
  nested := t.nested
  contracts k := by
    rw [quarterRadius_sq_eq]
    exact (congrArg (fun w => w ^ 2) (t.width_eq k)).le

/-- Transitive nesting for arbitrary `i ≤ j`. -/
theorem refines_of_le (t : RationalTower) {i j : Nat} (hij : i ≤ j) :
    (t.bracket j).Refines (t.bracket i) :=
  t.realBracket.refines hij

/-- The interval after `d` more steps refines the retained interval at stage `k`. -/
theorem refines_add (t : RationalTower) (k d : Nat) : (t.bracket (k + d)).Refines (t.bracket k) :=
  t.refines_of_le (Nat.le_add_right k d)

/-- Every stage-`k` bracket refines `initial`. -/
theorem refines_initial (t : RationalTower) (k : Nat) : (t.bracket k).Refines t.initial :=
  t.zero_eq ▸ t.refines_of_le (Nat.zero_le k)

/-- Productive `GeometricApproximation` sampling `(t.bracket k).lower` at stage `k`. -/
def source (t : RationalTower) : GeometricApproximation :=
  t.realBracket.source

/-- Productive operationally real `CoherentNamed` channel determined by `t`. -/
@[expose] def channel (t : RationalTower) : CoherentNamed :=
  CoherentNamed.ofApproximation t.source.toApproximation

/-- Operational realness of `t.channel` (every sample has zero imaginary part). -/
def isReal (t : RationalTower) : NamedEquivalent t.channel.name t.channel.conj.name :=
  t.realBracket.isReal

/-- `t.channel` satisfies `ApproxLe` lower and upper bounds against every stage-`k` rational bracket. -/
def inBracket (t : RationalTower) (k : Nat) :
    ApproxLe (Coherence.exact (realPoint (t.bracket k).lower)) t.channel ×
    ApproxLe t.channel (Coherence.exact (realPoint (t.bracket k).upper)) :=
  t.realBracket.inBracket k

end RationalTower

/-! ### Iterated scalar evaluation, iterated `GeometricApproximation`, and Lipschitz bounds -/

/-- Iterate scalar rational evaluation `j` times using `Dense.Rational.Ascending.ofAscending`. -/
@[expose] def iterateScalar (polynomial : CoefficientPolynomial) : Nat → Rational → Rational
  | 0, x => x
  | j + 1, x => (Ascending.ofAscending polynomial).eval (iterateScalar polynomial j x)

/-- Iterated `GeometricApproximation` evaluating `gaussianTable polynomial` `j` times on `src`. -/
def iterEvalSource (polynomial : CoefficientPolynomial) : Nat → GeometricApproximation → GeometricApproximation
  | 0, src => src
  | j + 1, src => Evaluation.evaluate (gaussianTable polynomial) (iterEvalSource polynomial j src)

/-- `iterEvalSource` sample at `k` equals `realPoint (iterateScalar polynomial j q)` when
`src.sample k = realPoint q`. -/
theorem iterEvalSource_sample (polynomial : CoefficientPolynomial) (src : GeometricApproximation)
    (k : Nat) {q : Rational} (h0 : src.sample k = realPoint q) :
    (j : Nat) → (iterEvalSource polynomial j src).sample k = realPoint (iterateScalar polynomial j q)
  | 0 => h0
  | j + 1 => by
    dsimp only [iterEvalSource, iterateScalar]
    rw [Evaluation.evaluate_sample, iterEvalSource_sample polynomial src k h0 j]
    change (gaussianPolynomial (Ascending.ofAscending polynomial)).eval
      (Gaussian.Cast.CoordinateTaylor.ofCoordinate (iterateScalar polynomial j q)) = _
    rw [eval_gaussianPolynomial]
    rfl

/-- `iterateChannel polynomial j (ofApproximation src)` is equivalent to
`ofApproximation (iterEvalSource polynomial j src)`. -/
def iterEvalSource_agrees (polynomial : CoefficientPolynomial) (src : GeometricApproximation) :
    (j : Nat) → NamedEquivalent (iterateChannel polynomial j (CoherentNamed.ofApproximation src.toApproximation)).name
      (CoherentNamed.ofApproximation (iterEvalSource polynomial j src).toApproximation).name
  | 0 => NamedEquivalent.refl _
  | j + 1 => by
    have ih := iterEvalSource_agrees polynomial src j
    have hLast : iterateChannel polynomial (j + 1) (CoherentNamed.ofApproximation src.toApproximation) =
        output polynomial (iterateChannel polynomial j (CoherentNamed.ofApproximation src.toApproximation)) :=
      (iterateMap_last (output polynomial) j (CoherentNamed.ofApproximation src.toApproximation)).symm
    exact hLast.symm ▸
      CoherentEvaluation.evaluate_agrees (gaussianTable polynomial)
        (iterateChannel polynomial j (CoherentNamed.ofApproximation src.toApproximation))
        (iterEvalSource polynomial j src) ih

/-- Paired enclosing span and squared Lipschitz bound for `iterateScalar polynomial j` on `span`. -/
def iterLipData (polynomial : CoefficientPolynomial) (span : Bounds) : Nat → Bounds × Rational
  | 0 => (span, 1)
  | j + 1 =>
    let (sp, L) := iterLipData polynomial span j
    let dP := Ascending.ofAscending polynomial
    let B := denseEvalSqBound dP sp
    let Lstep := denseEvalSqLipschitzBound dP sp
    let M := B + 1
    have hB : 0 ≤ B := (denseHornerSqBounds_nonneg dP sp).1
    have hM : 0 ≤ M := rat_add_nonneg hB (by decide)
    have hNegLe : -M ≤ M := by
      have h := add_le_add_direct hM hM
      have eL : (0 : Rational) + 0 = 0 := by decide
      have eR : M + M = M - -M := by ring1
      rw [eL, eR] at h
      exact le_of_sub_nonneg_direct h
    (⟨-M, M, hNegLe⟩, Lstep * L)

/-- The squared Lipschitz constant `(iterLipData polynomial span j).2` is nonnegative. -/
theorem iterLipData_nonneg (polynomial : CoefficientPolynomial) (span : Bounds) :
    (j : Nat) → 0 ≤ (iterLipData polynomial span j).2
  | 0 => by change (0 : Rational) ≤ 1; decide
  | j + 1 => by
    dsimp only [iterLipData]
    exact mul_nonneg_direct
      (denseHornerSqBounds_nonneg (Ascending.ofAscending polynomial) (iterLipData polynomial span j).1).2
      (iterLipData_nonneg polynomial span j)

/-- Every point `q ∈ span` maps under `iterateScalar polynomial j` into `(iterLipData polynomial span j).1`. -/
theorem iterLipData_contains (polynomial : CoefficientPolynomial) (span : Bounds) {q : Rational}
    (hq : span.Contains q) :
    (j : Nat) → (iterLipData polynomial span j).1.Contains (iterateScalar polynomial j q)
  | 0 => hq
  | j + 1 => by
    have ih := iterLipData_contains polynomial span hq j
    dsimp only [iterLipData, iterateScalar]
    set sp := (iterLipData polynomial span j).1
    set dP := Ascending.ofAscending polynomial
    set v := dP.eval (iterateScalar polynomial j q)
    have hSq : v ^ 2 ≤ denseEvalSqBound dP sp := eval_sq_le dP sp ih
    have hAbs := abs_le_sq_add_one v
    have hAdd : v ^ 2 + 1 ≤ denseEvalSqBound dP sp + 1 := add_le_add_right_direct hSq 1
    have hNeg : -(denseEvalSqBound dP sp + 1) ≤ -(v ^ 2 + 1) := by
      have h := sub_le_sub_left_direct hAdd 0
      have e1 : (0 : Rational) - (denseEvalSqBound dP sp + 1) = -(denseEvalSqBound dP sp + 1) := by ring1
      have e2 : (0 : Rational) - (v ^ 2 + 1) = -(v ^ 2 + 1) := by ring1
      rw [e1, e2] at h; exact h
    exact ⟨hNeg.trans hAbs.1, hAbs.2.trans hAdd⟩

/-- Squared Lipschitz inequality for `iterateScalar polynomial j` on `span`. -/
theorem iterLipData_sub_sq_le (polynomial : CoefficientPolynomial) (span : Bounds) {q1 q2 : Rational}
    (h1 : span.Contains q1) (h2 : span.Contains q2) :
    (j : Nat) → (iterateScalar polynomial j q1 - iterateScalar polynomial j q2) ^ 2 ≤
      (iterLipData polynomial span j).2 * (q1 - q2) ^ 2
  | 0 => by
    dsimp only [iterLipData, iterateScalar]
    have e : (1 : Rational) * (q1 - q2) ^ 2 = (q1 - q2) ^ 2 := by ring1
    rw [e]
  | j + 1 => by
    have ih := iterLipData_sub_sq_le polynomial span h1 h2 j
    have c1 := iterLipData_contains polynomial span h1 j
    have c2 := iterLipData_contains polynomial span h2 j
    dsimp only [iterLipData, iterateScalar]
    set sp := (iterLipData polynomial span j).1
    set dP := Ascending.ofAscending polynomial
    have hStep := eval_sub_sq_le dP sp c1 c2
    have hLstep : 0 ≤ denseEvalSqLipschitzBound dP sp := (denseHornerSqBounds_nonneg dP sp).2
    have hMul := mul_le_mul_of_nonneg_left_direct ih hLstep
    have eAssoc : denseEvalSqLipschitzBound dP sp * ((iterLipData polynomial span j).2 * (q1 - q2) ^ 2) =
        (denseEvalSqLipschitzBound dP sp * (iterLipData polynomial span j).2) * (q1 - q2) ^ 2 := by ring1
    rw [eAssoc] at hMul
    exact hStep.trans hMul

/-- Direct `ApproxLe` lifting for `RationalTower`: if for every `k ≥ K` the rational point
`iterateScalar polynomial j (t.bracket k).lower` lies within `C * width k` of `[lo, hi]`,
then `iterateChannel polynomial j t.channel` satisfies `ApproxLe` against `lo` and `hi`. -/
def approxLe_iterate_of_rational_bounds (polynomial : CoefficientPolynomial) (t : RationalTower)
    (j K : Nat) (lo hi : Rational) (C : Rational)
    (hNear : ∀ k, K ≤ k →
      lo - C * ((t.bracket k).upper - (t.bracket k).lower) ≤ iterateScalar polynomial j (t.bracket k).lower ∧
      iterateScalar polynomial j (t.bracket k).lower ≤ hi + C * ((t.bracket k).upper - (t.bracket k).lower)) :
    ApproxLe (Coherence.exact (realPoint lo)) (iterateChannel polynomial j t.channel) ×
    ApproxLe (iterateChannel polynomial j t.channel) (Coherence.exact (realPoint hi)) := by
  let evalSrc := iterEvalSource polynomial j t.source
  let evalEq := iterEvalSource_agrees polynomial t.source j
  let stage := fun (eps : Rational) (_ : 0 < eps) => t.realBracket.widthStage C K eps
  have hEvalBound := RealOrder.ApproxLe.ofSampleBounds evalSrc lo hi stage (fun eps positive m later => by
    have afterK := (t.realBracket.widthStage_ge C K eps).trans later
    have slack := t.realBracket.widthStage_accurate C positive later
    have near := hNear m afterK
    have sample : evalSrc.sample m = realPoint (iterateScalar polynomial j (t.bracket m).lower) :=
      iterEvalSource_sample polynomial t.source m rfl j
    rw [sample]
    constructor
    · have translated := add_le_add_right_direct near.1 (C * (t.bracket m).width)
      have cancel : lo - C * ((t.bracket m).upper - (t.bracket m).lower) + C * (t.bracket m).width = lo := by
        unfold Interval.Bounds.width
        ring1
      rw [cancel] at translated
      exact translated.trans (rat_add_le_add_left slack _)
    · exact near.2.trans (rat_add_le_add_left slack _))
  exact ⟨hEvalBound.1.replaceRight evalEq.symm, hEvalBound.2.replaceLeft evalEq.symm⟩

/-- General `ApproxLe` lifting for `RationalTower` against arbitrary `CoherentNamed` bounds `lo, hi`:
works directly on `ofApproximation evalXSrc` and `ofApproximation evalZSrc` (where `State = Nat`),
then transports via `ApproxLe.replaceLeft` / `ApproxLe.replaceRight`. -/
def approxLe_iterate_of_witnesses (polynomial : CoefficientPolynomial) (t : RationalTower)
    (j K : Nat) (lo hi : CoherentNamed)
    (z : Nat → CoherentNamed)
    (zReal : ∀ k, NamedEquivalent (z k).name (z k).conj.name)
    (zInBracket : ∀ k, K ≤ k →
      ApproxLe (Coherence.exact (realPoint (t.bracket k).lower)) (z k) ×
      ApproxLe (z k) (Coherence.exact (realPoint (t.bracket k).upper)))
    (zBounds : ∀ k, K ≤ k →
      ApproxLe lo (iterateChannel polynomial j (z k)) ×
      ApproxLe (iterateChannel polynomial j (z k)) hi) :
    ApproxLe lo (iterateChannel polynomial j t.channel) ×
    ApproxLe (iterateChannel polynomial j t.channel) hi := by
  have lowerPad : t.initial.lower - 1 ≤ t.initial.lower :=
    (sub_le_sub_left_direct (by decide : (0 : Rational) ≤ 1) t.initial.lower).trans_eq (by ring1)
  have upperPad : t.initial.upper ≤ t.initial.upper + 1 :=
    (add_zero _).symm.trans_le (rat_add_le_add_left (by decide : (0 : Rational) ≤ 1) _)
  let padSpan : Bounds := ⟨t.initial.lower - 1, t.initial.upper + 1, lowerPad.trans (t.initial.valid.trans upperPad)⟩
  let Lsq := (iterLipData polynomial padSpan j).2
  have hLsqNonneg : 0 ≤ Lsq := iterLipData_nonneg polynomial padSpan j
  let factor := 2 * Lsq
  have factorNonneg : 0 ≤ factor := mul_nonneg_direct (by decide) hLsqNonneg
  let evalXSrc := iterEvalSource polynomial j t.source
  let evalXEq := iterEvalSource_agrees polynomial t.source j
  let evalXCh := CoherentNamed.ofApproximation evalXSrc.toApproximation
  -- Core helper: given `half > 0`, pick `k ≥ K` and `mZ0` so for ALL `i ≥ k` and `mZ ≥ mZ0`,
  -- `|(evalXSrc.sample i).re - (evalZSrc.sample mZ).re| ≤ half`.
  let buildClose : (half : Rational) → 0 < half →
      (k : Nat) × PLift (K ≤ k) × (srcZ : GeometricApproximation) ×
      (zEq : NamedEquivalent (z k).name (CoherentNamed.ofApproximation srcZ.toApproximation).name) ×
      (mZ0 : Nat) ×
      PLift (∀ {i mZ : Nat}, k ≤ i → mZ0 ≤ mZ →
        ((iterEvalSource polynomial j srcZ).sample mZ).re - (evalXSrc.sample i).re ≤ half ∧
        (evalXSrc.sample i).re - ((iterEvalSource polynomial j srcZ).sample mZ).re ≤ half) := fun half halfPos => by
    let allowance := half ^ 2 / 2
    have positive : 0 < allowance := Fraction.half_positive (pow_pos_direct halfPos 2)
    let paid := t.realBracket.stageForSquaredWidth factor factorNonneg K allowance positive
    let k := paid.val
    have hKk : K ≤ k := paid.property.1
    let srcZ := RealProjection.source (z k)
    let zProj := CoherentNamed.ofApproximation srcZ.toApproximation
    let zEq : NamedEquivalent (z k).name zProj.name := RealProjection.equivalent (z k) (zReal k)
    let wk := (t.bracket k).upper - (t.bracket k).lower
    let depth := Search.firstQuarterBelow factor 0 allowance
    let delta := (1 / 2 : Rational) ^ depth
    have hDeltaPos : 0 < delta := pow_pos_direct (by decide) _
    have hDeltaLe1 : delta ≤ 1 := Approximation.Rational.Budget.Dyadic.half_pow_le_one _
    have deltaBound : factor * delta ^ 2 ≤ allowance := by
      have small := Search.firstQuarterBelow_accurate factor factorNonneg 0 allowance positive
      rw [quarterRadius_eq_mul_pow] at small
      exact (congrArg (factor * ·) (Rat.Dyadic.half_pow_sq depth)).trans_le small.le
    have widthBound : factor * wk ^ 2 ≤ allowance := paid.property.2.le
    have movement : Lsq * (wk + delta) ^ 2 ≤ half ^ 2 := by
      calc
        _ ≤ Lsq * (2 * (wk ^ 2 + delta ^ 2)) :=
          mul_le_mul_of_nonneg_left_direct (Rat.Bounds.Square.add_sq_le_two wk delta) hLsqNonneg
        _ = factor * wk ^ 2 + factor * delta ^ 2 := by dsimp only [factor]; ring1
        _ ≤ allowance + allowance := add_le_add_direct widthBound deltaBound
        _ = half ^ 2 := Fraction.half_add_half _
    let zIn := zInBracket k hKk
    let zLo := zIn.1.replaceRight zEq
    let zHi := zIn.2.replaceLeft zEq
    let ⟨_, mzLo, ⟨_, _, bLo⟩⟩ := zLo.bound delta hDeltaPos
    let ⟨mzHi, _, ⟨_, _, bHi⟩⟩ := zHi.bound delta hDeltaPos
    let mZ0 : Nat := (show Nat from mzLo) + (show Nat from mzHi)
    refine ⟨k, ⟨hKk⟩, srcZ, zEq, mZ0, ⟨fun {i mZ} hki hmZ => ?_⟩⟩
    have hLoZ : (t.bracket k).lower - delta ≤ (srcZ.sample mZ).re := by
      have h := bLo (by change _ = _; rfl) ⟨mZ, (Nat.le_add_right _ _).trans hmZ, rfl⟩
      change (t.bracket k).lower ≤ (srcZ.sample mZ).re + delta at h
      have h1 := sub_le_sub_right_direct h delta
      have eR : (srcZ.sample mZ).re + delta - delta = (srcZ.sample mZ).re := by ring1
      rwa [eR] at h1
    have hHiZ : (srcZ.sample mZ).re ≤ (t.bracket k).upper + delta := by
      have h := bHi ⟨mZ, (Nat.le_add_left _ _).trans hmZ, rfl⟩ (by change _ = _; rfl)
      change (srcZ.sample mZ).re ≤ (t.bracket k).upper + delta at h
      exact h
    have hRefInit := t.refines_initial k
    have hRefI := t.refines_of_le hki
    have hXInPad : padSpan.Contains (t.bracket i).lower :=
      ⟨lowerPad.trans (hRefInit.1.trans hRefI.1), ((t.bracket i).valid.trans (hRefI.2.trans hRefInit.2)).trans upperPad⟩
    have hZInPad : padSpan.Contains (srcZ.sample mZ).re :=
      ⟨(sub_le_sub_direct hRefInit.1 hDeltaLe1).trans hLoZ,
       hHiZ.trans (add_le_add_direct hRefInit.2 hDeltaLe1)⟩
    have hDiffLe : ((t.bracket i).lower - (srcZ.sample mZ).re) ^ 2 ≤ (wk + delta) ^ 2 := by
      have hU : (t.bracket i).lower - (srcZ.sample mZ).re ≤ wk + delta := by
        have h1 : (t.bracket i).lower ≤ (t.bracket k).upper := (t.bracket i).valid.trans hRefI.2
        have h2 := sub_le_sub_direct h1 hLoZ
        have eR : (t.bracket k).upper - ((t.bracket k).lower - delta) = wk + delta := by
          dsimp only [wk]; ring1
        rwa [eR] at h2
      have hL : -(wk + delta) ≤ (t.bracket i).lower - (srcZ.sample mZ).re := by
        have h2 := sub_le_sub_direct hRefI.1 hHiZ
        have eL : (t.bracket k).lower - ((t.bracket k).upper + delta) = -(wk + delta) := by
          dsimp only [wk]; ring1
        rwa [eL] at h2
      exact sq_le_sq_of_signed hL hU
    have hLipSq := (iterLipData_sub_sq_le polynomial padSpan hXInPad hZInPad j).trans
      ((mul_le_mul_of_nonneg_left_direct hDiffLe hLsqNonneg).trans movement)
    have hLipBnd := Rat.Bounds.Square.signed_bounds_of_sq_le_sq halfPos.le hLipSq
    have hSampleX : evalXSrc.sample i = realPoint (iterateScalar polynomial j (t.bracket i).lower) :=
      iterEvalSource_sample polynomial t.source i rfl j
    have hSrcZReal : srcZ.sample mZ = realPoint (srcZ.sample mZ).re := by
      apply Gaussian.Basic.ext
      · rfl
      · exact RealProjection.source_sample_im (z k) mZ
    have hSampleZ : (iterEvalSource polynomial j srcZ).sample mZ =
        realPoint (iterateScalar polynomial j (srcZ.sample mZ).re) :=
      iterEvalSource_sample polynomial srcZ mZ hSrcZReal j
    rw [hSampleX, hSampleZ]
    change iterateScalar polynomial j (srcZ.sample mZ).re - iterateScalar polynomial j (t.bracket i).lower ≤ half ∧
      iterateScalar polynomial j (t.bracket i).lower - iterateScalar polynomial j (srcZ.sample mZ).re ≤ half
    refine ⟨?_, hLipBnd.2⟩
    have h := sub_le_sub_left_direct hLipBnd.1 0
    have eL : 0 - -half = half := by ring1
    have eR : 0 - (iterateScalar polynomial j (t.bracket i).lower -
        iterateScalar polynomial j (srcZ.sample mZ).re) =
        iterateScalar polynomial j (srcZ.sample mZ).re -
        iterateScalar polynomial j (t.bracket i).lower := by ring1
    rw [eL, eR] at h; exact h
  have hEvalBounds : ApproxLe lo evalXCh × ApproxLe evalXCh hi := by
    refine ⟨⟨fun eps epsPos => ?_⟩, ⟨fun eps epsPos => ?_⟩⟩
    · let half : Rational := eps / 2
      have halfPos : 0 < half := div_pos_direct epsPos (by decide)
      let ⟨k, ⟨hKk⟩, srcZ, zEq, mZ0, ⟨hClose⟩⟩ := buildClose half halfPos
      let evalZEq := (iterate_congr polynomial j zEq).trans (iterEvalSource_agrees polynomial srcZ j)
      let loZ := (zBounds k hKk).1.replaceRight evalZEq
      let ⟨slo, mZ1, ⟨plo, _, bLo⟩⟩ := loZ.bound half halfPos
      let mZ : Nat := mZ0 + (show Nat from mZ1)
      refine ⟨slo, k, ⟨plo, fun {v} hv => let ⟨m, _, hm⟩ := hv; ⟨m, Nat.zero_le m, hm⟩, fun {vlo vx} hvlo hvx => ?_⟩⟩
      obtain ⟨i, hki, hxEq⟩ := hvx
      have h1 : vlo.re ≤ ((iterEvalSource polynomial j srcZ).sample mZ).re + half :=
        bLo hvlo ⟨mZ, Nat.le_add_left _ _, rfl⟩
      have h2 : ((iterEvalSource polynomial j srcZ).sample mZ).re - (evalXSrc.sample i).re ≤ half :=
        (hClose hki (Nat.le_add_right mZ0 (show Nat from mZ1))).1
      rw [hxEq]; change vlo.re ≤ (evalXSrc.sample i).re + eps
      have hSum := add_le_add_direct h1 h2
      have hShift := sub_le_sub_right_direct hSum ((iterEvalSource polynomial j srcZ).sample mZ).re
      have eL : vlo.re + (((iterEvalSource polynomial j srcZ).sample mZ).re - (evalXSrc.sample i).re) -
          ((iterEvalSource polynomial j srcZ).sample mZ).re = vlo.re - (evalXSrc.sample i).re := by ring1
      have eR : ((iterEvalSource polynomial j srcZ).sample mZ).re + half + half -
          ((iterEvalSource polynomial j srcZ).sample mZ).re = eps := by
        have e : half + half = eps := by
          dsimp only [half]; rw [Fraction.Field.div_eq_mul_inv_direct]
          have h2 : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide
          calc eps * (2 : Rational)⁻¹ + eps * (2 : Rational)⁻¹
              = eps * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) := by ring1
            _ = eps * 1 := by rw [h2]
            _ = eps := by ring1
        calc ((iterEvalSource polynomial j srcZ).sample mZ).re + half + half -
            ((iterEvalSource polynomial j srcZ).sample mZ).re = half + half := by ring1
          _ = eps := e
      rw [eL, eR] at hShift
      have hFin := add_le_add_right_direct hShift (evalXSrc.sample i).re
      have e1 : vlo.re - (evalXSrc.sample i).re + (evalXSrc.sample i).re = vlo.re := by ring1
      have e2 : eps + (evalXSrc.sample i).re = (evalXSrc.sample i).re + eps := by ring1
      rw [e1, e2] at hFin; exact hFin
    · let half : Rational := eps / 2
      have halfPos : 0 < half := div_pos_direct epsPos (by decide)
      let ⟨k, ⟨hKk⟩, srcZ, zEq, mZ0, ⟨hClose⟩⟩ := buildClose half halfPos
      let evalZEq := (iterate_congr polynomial j zEq).trans (iterEvalSource_agrees polynomial srcZ j)
      let hiZ := (zBounds k hKk).2.replaceLeft evalZEq
      let ⟨mZ1, shi, ⟨_, phi, bHi⟩⟩ := hiZ.bound half halfPos
      let mZ : Nat := mZ0 + (show Nat from mZ1)
      refine ⟨k, shi, ⟨fun {v} hv => let ⟨m, _, hm⟩ := hv; ⟨m, Nat.zero_le m, hm⟩, phi, fun {vx vhi} hvx hvhi => ?_⟩⟩
      obtain ⟨i, hki, hxEq⟩ := hvx
      have h1 : ((iterEvalSource polynomial j srcZ).sample mZ).re ≤ vhi.re + half :=
        bHi ⟨mZ, Nat.le_add_left _ _, rfl⟩ hvhi
      have h2 : (evalXSrc.sample i).re - ((iterEvalSource polynomial j srcZ).sample mZ).re ≤ half :=
        (hClose hki (Nat.le_add_right mZ0 (show Nat from mZ1))).2
      rw [hxEq]; change (evalXSrc.sample i).re ≤ vhi.re + eps
      have hSum := add_le_add_direct h2 h1
      have hFin : (evalXSrc.sample i).re ≤ vhi.re + eps := by
        have eL : (evalXSrc.sample i).re - ((iterEvalSource polynomial j srcZ).sample mZ).re +
            ((iterEvalSource polynomial j srcZ).sample mZ).re = (evalXSrc.sample i).re := by ring1
        have eR : half + (vhi.re + half) = vhi.re + eps := by
          have e : half + half = eps := by
            dsimp only [half]; rw [Fraction.Field.div_eq_mul_inv_direct]
            have h2 : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide
            calc eps * (2 : Rational)⁻¹ + eps * (2 : Rational)⁻¹
                = eps * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) := by ring1
              _ = eps * 1 := by rw [h2]
              _ = eps := by ring1
          calc half + (vhi.re + half) = vhi.re + (half + half) := by ring1
            _ = vhi.re + eps := by rw [e]
        rw [eL, eR] at hSum; exact hSum
      exact hFin
  exact ⟨hEvalBounds.1.replaceRight evalXEq.symm, hEvalBounds.2.replaceLeft evalXEq.symm⟩

/-! ### Universal `LinkChain` pullback engine (for EVERY validated three-cycle `Input`) -/

/-- View any `IntervalWithin l r` as an `OwnedInterval`. -/
@[expose] def ownedOfWithin {l r : CoherentNamed} (sub : IntervalWithin l r) : OwnedInterval :=
  { left := sub.left, right := sub.right
    leftOwner := sub.leftOwner, rightOwner := sub.rightOwner
    leftReal := sub.leftReal, rightReal := sub.rightReal
    order := sub.order }

/-- One certified single-step covering link `src → tgt` under `polynomial`, recording both
endpoint covering and forward point containment `P(src) ⊆ tgt`. -/
structure CoverLink (polynomial : CoefficientPolynomial) (src tgt : OwnedInterval) : Type 2 where
  /-- Endpoint images of `src` cover `tgt`. -/
  covers : Covers (gaussianTable polynomial) src.left src.right tgt.left tgt.right
  /-- Every point of `src` maps into `tgt` under one application of `polynomial`. -/
  stepPoint : (pt : IntervalWithin.Point src.full) →
    { next : IntervalWithin.Point tgt.full // next.channel = output polynomial pt.channel }

constructive_injectivity CoverLink

/-- Build a `CoverLink` from any `Itinerary.PullbackStep`. -/
def coverLinkOfStep {polynomial : CoefficientPolynomial} {outer tgt : OwnedInterval}
    {cov : Covers (gaussianTable polynomial) outer.left outer.right tgt.left tgt.right}
    {inner : IntervalWithin tgt.left tgt.right} {req : Option Rational}
    (step : PullbackStep polynomial outer tgt cov inner req) :
    CoverLink polynomial (ownedOfWithin step.interval) (ownedOfWithin inner) :=
  { covers := match step.endpointImages with
      | .inl ⟨hL, hR⟩ => .inl ⟨.inr hL, .inr hR.symm⟩
      | .inr ⟨hL, hR⟩ => .inr ⟨.inr hR, .inr hL.symm⟩
    stepPoint := fun pt =>
      let pt' : IntervalWithin.Point step.interval :=
        ⟨pt.channel, pt.owner, pt.real, pt.lower, pt.upper⟩
      let ⟨nxt, eq⟩ := step.stepPoint pt'
      ⟨⟨nxt.channel, nxt.owner, nxt.real, nxt.lower, nxt.upper⟩, eq⟩ }

/-- Finite chain of single-step `CoverLink`s of length `n` from `A` to `B`. -/
inductive LinkChain (polynomial : CoefficientPolynomial) : Nat → OwnedInterval → OwnedInterval → Type 2 where
  /-- Zero-step identity chain on `I`. -/
  | nil (I : OwnedInterval) : LinkChain polynomial 0 I I
  /-- Prepend a single-step `CoverLink A B` onto a length-`n` chain `B → C`. -/
  | cons {n : Nat} {A B C : OwnedInterval}
      (link : CoverLink polynomial A B) (rest : LinkChain polynomial n B C) :
      LinkChain polynomial (n + 1) A C

namespace LinkChain

/-- Concatenate `LinkChain P m A B` with `LinkChain P n B C` into `LinkChain P (m + n) A C`. -/
def append {polynomial : CoefficientPolynomial} {m n : Nat} {A B C : OwnedInterval}
    (c1 : LinkChain polynomial m A B) (c2 : LinkChain polynomial n B C) :
    LinkChain polynomial (m + n) A C :=
  match m, c1 with
  | 0, .nil _ => (Nat.zero_add n).symm ▸ c2
  | m' + 1, .cons link rest =>
    (Nat.succ_add m' n).symm ▸ .cons link (append rest c2)

/-- Forward-map any point `pt ∈ A` along a `LinkChain P n A B` to `P^[n](pt) ∈ B`. -/
def mapPoint {polynomial : CoefficientPolynomial} : {n : Nat} → {A B : OwnedInterval} →
    LinkChain polynomial n A B → (pt : IntervalWithin.Point A.full) →
    { endPt : IntervalWithin.Point B.full // endPt.channel = iterateChannel polynomial n pt.channel }
  | 0, _, _, .nil _, pt => ⟨pt, rfl⟩
  | _ + 1, _, _, .cons link rest, pt =>
    let ⟨pt1, eq1⟩ := link.stepPoint pt
    let ⟨endPt, eqEnd⟩ := mapPoint rest pt1
    ⟨endPt, eqEnd.trans (congrArg (iterateChannel polynomial _) eq1)⟩

/-- Pull any `inner : IntervalWithin B.left B.right` backward through `LinkChain P n A B`. -/
def pullback {polynomial : CoefficientPolynomial} : {n : Nat} → {A B : OwnedInterval} →
    LinkChain polynomial n A B → (inner : IntervalWithin B.left B.right) →
    (sub : IntervalWithin A.left A.right) ×
    LinkChain polynomial n (ownedOfWithin sub) (ownedOfWithin inner)
  | 0, _, _, .nil _, inner => ⟨inner, .nil (ownedOfWithin inner)⟩
  | _ + 1, A, _, .cons link rest, inner =>
    let ⟨subB, rest'⟩ := pullback rest inner
    let step := pullbackStep A _ link.covers subB none
    ⟨step.interval, .cons (coverLinkOfStep step) rest'⟩

/-- Build a `LinkChain` directly from any admissible Markov path `w_0 → ... → w_n` in a `MarkovGraph`. -/
def ofMarkovPath {polynomial : CoefficientPolynomial} {k : Nat}
    {partition : OrderedPartition k} (graph : MarkovGraph polynomial partition) :
    (len : Nat) → (path : Fin (len + 1) → Fin k) →
    ((i : Fin len) → graph.adj (path i.castSucc) (path i.succ) = true) →
    (inner : IntervalWithin (partition.region (path ⟨len, Nat.lt_succ_self len⟩)).left
      (partition.region (path ⟨len, Nat.lt_succ_self len⟩)).right) →
    (sub : IntervalWithin (partition.region (path ⟨0, Nat.zero_lt_succ len⟩)).left
      (partition.region (path ⟨0, Nat.zero_lt_succ len⟩)).right) ×
    LinkChain polynomial len (ownedOfWithin sub) (ownedOfWithin inner)
  | 0, _, _, inner => ⟨inner, .nil (ownedOfWithin inner)⟩
  | len + 1, path, valid, inner =>
    let ⟨subNext, rest⟩ := ofMarkovPath graph len (tailPath path) (tailPath_valid valid) inner
    let step := pullbackStep
      (partition.region (path ⟨0, Nat.zero_lt_succ (len + 1)⟩))
      (partition.region (path ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ len)⟩))
      (graph.cover (path ⟨0, Nat.zero_lt_succ (len + 1)⟩)
        (path ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ len)⟩)
        (valid ⟨0, Nat.zero_lt_succ len⟩))
      subNext none
    ⟨step.interval, .cons (coverLinkOfStep step) rest⟩

/-- Lift any `Point` of `(ownedOfWithin sub).full` into `Point A.full`. -/
def liftPoint {A : OwnedInterval} {sub : IntervalWithin A.left A.right}
    (pt : IntervalWithin.Point (ownedOfWithin sub).full) : IntervalWithin.Point A.full :=
  ⟨pt.channel, pt.owner, pt.real,
   (WeakThenWeak.build sub.lowerInside pt.lower).bound,
   (WeakThenWeak.build pt.upper sub.upperInside).bound⟩

/-- Left endpoint of any `OwnedInterval` as a `Point I.full`. -/
def leftPoint (I : OwnedInterval) : IntervalWithin.Point I.full :=
  ⟨I.left, I.leftOwner, I.leftReal, .inr (NamedEquivalent.refl _), .inl I.order⟩

end LinkChain

/-! ### Universal 3-region `RefinedThreeCycle` chaotic tower (for EVERY `Input`) -/

/-- Map abstract state `s ∈ {0, 1, 2}` to its region index in `ref.partition`. -/
@[expose] def refRegion {input : Input} (ref : RefinedThreeCycle input) (s : Nat) : Fin 3 :=
  if ref.isForward then
    if h : s < 3 then ⟨s, h⟩ else ⟨0, by decide⟩
  else
    if h : s < 3 then ⟨2 - s, by omega0⟩ else ⟨2, by decide⟩

/-- Every valid abstract transition `validEdge3 u v = true` induces an edge in `ref.graph`. -/
theorem refRegion_edge {input : Input} (ref : RefinedThreeCycle input) {u v : Nat}
    (hu : u < 3) (hv : v < 3) (hE : validEdge3 u v = true) :
    ref.graph.adj (refRegion ref u) (refRegion ref v) = true := by
  unfold validEdge3 at hE
  cases u with
  | zero =>
    cases v with
    | zero => nomatch hE
    | succ v1 =>
      cases v1 with
      | zero =>
        have h1 : refRegion ref 0 = if ref.isForward then ⟨0, by decide⟩ else ⟨2, by decide⟩ := by
          unfold refRegion; cases ref.isForward <;> rfl
        have h2 : refRegion ref 1 = ⟨1, by decide⟩ := by
          unfold refRegion; cases ref.isForward <;> rfl
        rw [h1, h2]; exact ref.edge_a_mid
      | succ v2 =>
        have h0 : v2 = 0 := by omega0
        subst h0
        have h1 : refRegion ref 0 = if ref.isForward then ⟨0, by decide⟩ else ⟨2, by decide⟩ := by
          unfold refRegion; cases ref.isForward <;> rfl
        have h2 : refRegion ref 2 = if ref.isForward then ⟨2, by decide⟩ else ⟨0, by decide⟩ := by
          unfold refRegion; cases ref.isForward <;> rfl
        rw [h1, h2]; exact ref.edge_a_far
  | succ u1 =>
    cases u1 with
    | zero =>
      cases v with
      | zero => nomatch hE
      | succ v1 =>
        cases v1 with
        | zero =>
          have h1 : refRegion ref 1 = ⟨1, by decide⟩ := by
            unfold refRegion; cases ref.isForward <;> rfl
          rw [h1]; exact ref.edge_mid_mid
        | succ v2 =>
          have h0 : v2 = 0 := by omega0
          subst h0
          have h1 : refRegion ref 1 = ⟨1, by decide⟩ := by
            unfold refRegion; cases ref.isForward <;> rfl
          have h2 : refRegion ref 2 = if ref.isForward then ⟨2, by decide⟩ else ⟨0, by decide⟩ := by
            unfold refRegion; cases ref.isForward <;> rfl
          rw [h1, h2]; exact ref.edge_mid_far
    | succ u2 =>
      have hu0 : u2 = 0 := by omega0
      subst hu0
      cases v with
      | zero =>
        have h1 : refRegion ref 2 = if ref.isForward then ⟨2, by decide⟩ else ⟨0, by decide⟩ := by
          unfold refRegion; cases ref.isForward <;> rfl
        have h2 : refRegion ref 0 = if ref.isForward then ⟨0, by decide⟩ else ⟨2, by decide⟩ := by
          unfold refRegion; cases ref.isForward <;> rfl
        rw [h1, h2]; exact ref.edge_far_a
      | succ v1 =>
        cases v1 with
        | zero => nomatch hE
        | succ _ => nomatch hE

/-- Helper: obtain a closed rational bracket strictly enclosing an algebraic `OwnedInterval`. -/
def rationalEnclosure (I : OwnedInterval) :
    (B : Bounds) × PLift (0 < B.upper - B.lower) ×
    Weak (Coherence.exact (realPoint B.lower)) I.left ×
    Weak I.right (Coherence.exact (realPoint B.upper)) := by
  let srcL := RealProjection.source I.left
  let srcR := RealProjection.source I.right
  let eqL : NamedEquivalent I.left.name (CoherentNamed.ofApproximation srcL.toApproximation).name :=
    RealProjection.equivalent I.left I.leftReal
  let eqR : NamedEquivalent I.right.name (CoherentNamed.ofApproximation srcR.toApproximation).name :=
    RealProjection.equivalent I.right I.rightReal
  let M : Rational := srcL.centerBound + srcR.centerBound + 2
  have hM : 0 < M :=
    add_pos_of_nonneg_of_pos_direct (rat_add_nonneg srcL.centerBound_nonneg srcR.centerBound_nonneg) (by decide)
  let B : Bounds := ⟨-M, M, by
    have h := add_pos_of_pos_of_nonneg_direct hM hM.le
    have e : M + M = M - -M := by ring1
    rw [e] at h; exact le_of_sub_nonneg_direct h.le⟩
  have hW : 0 < B.upper - B.lower := by
    change 0 < M - -M
    have e : M - -M = M + M := by ring1
    rw [e]; exact add_pos_of_pos_of_nonneg_direct hM hM.le
  have hStrictL : Strict (Coherence.exact (realPoint (-M))) I.left := by
    have h1 : Strict (Coherence.exact (realPoint (-M)))
        (CoherentNamed.ofApproximation srcL.toApproximation) :=
      { firstState := (Coherence.exact (realPoint (-M))).name.state
        firstPersists := fun hv => hv
        secondState := (CoherentNamed.ofApproximation srcL.toApproximation).name.state
        secondPersists := fun hv => hv
        gap := 1
        positive := by decide
        lower := fun {x y} hx hy => by
          obtain ⟨m, _, hyEq⟩ := hy
          have hxEq : x = realPoint (-M) := hx
          have hSq : (srcL.sample m).re ^ 2 ≤ srcL.centerBound := by
            have hA : (srcL.sample m).re ^ 2 ≤ normSq (srcL.sample m) := by
              change (srcL.sample m).re ^ 2 ≤ (srcL.sample m).re ^ 2 + (srcL.sample m).im ^ 2
              have h := rat_add_le_add_left (sq_nonneg_direct (srcL.sample m).im) ((srcL.sample m).re ^ 2)
              have e : (srcL.sample m).re ^ 2 + 0 = (srcL.sample m).re ^ 2 := by ring1
              rwa [e] at h
            exact hA.trans (srcL.sample_bounded m)
          have hAbs := (abs_le_sq_add_one (srcL.sample m).re).1
          have hLeM : (srcL.sample m).re ^ 2 + 1 ≤ M - 1 := by
            have hC : srcL.centerBound ≤ srcL.centerBound + srcR.centerBound := by
              have h := rat_add_le_add_left srcR.centerBound_nonneg srcL.centerBound
              have e : srcL.centerBound + 0 = srcL.centerBound := by ring1
              rw [e] at h; exact h
            have hA := add_le_add_right_direct (hSq.trans hC) 1
            have eR : srcL.centerBound + srcR.centerBound + 1 = M - 1 := by dsimp only [M]; ring1
            rwa [eR] at hA
          rw [hxEq, hyEq]
          change 1 ≤ (srcL.sample m).re - -M
          have hNeg : -(M - 1) ≤ -((srcL.sample m).re ^ 2 + 1) := by
            have h := sub_le_sub_left_direct hLeM 0
            have e1 : 0 - (M - 1) = -(M - 1) := by ring1
            have e2 : 0 - ((srcL.sample m).re ^ 2 + 1) = -((srcL.sample m).re ^ 2 + 1) := by ring1
            rw [e1, e2] at h; exact h
          have hFinal := add_le_add_right_direct (hNeg.trans hAbs) M
          have eL : -(M - 1) + M = 1 := by ring1
          have eR : (srcL.sample m).re + M = (srcL.sample m).re - -M := by ring1
          rw [eL, eR] at hFinal; exact hFinal }
    exact (h1.replaceSecond eqL.symm).2.val
  have hStrictR : Strict I.right (Coherence.exact (realPoint M)) := by
    have h1 : Strict (CoherentNamed.ofApproximation srcR.toApproximation)
        (Coherence.exact (realPoint M)) :=
      { firstState := (CoherentNamed.ofApproximation srcR.toApproximation).name.state
        firstPersists := fun hv => hv
        secondState := (Coherence.exact (realPoint M)).name.state
        secondPersists := fun hv => hv
        gap := 1
        positive := by decide
        lower := fun {x y} hx hy => by
          obtain ⟨m, _, hxEq⟩ := hx
          have hyEq : y = realPoint M := hy
          have hSq : (srcR.sample m).re ^ 2 ≤ srcR.centerBound := by
            have hA : (srcR.sample m).re ^ 2 ≤ normSq (srcR.sample m) := by
              change (srcR.sample m).re ^ 2 ≤ (srcR.sample m).re ^ 2 + (srcR.sample m).im ^ 2
              have h := rat_add_le_add_left (sq_nonneg_direct (srcR.sample m).im) ((srcR.sample m).re ^ 2)
              have e : (srcR.sample m).re ^ 2 + 0 = (srcR.sample m).re ^ 2 := by ring1
              rwa [e] at h
            exact hA.trans (srcR.sample_bounded m)
          have hAbs := (abs_le_sq_add_one (srcR.sample m).re).2
          have hLeM : (srcR.sample m).re ^ 2 + 1 ≤ M - 1 := by
            have hC : srcR.centerBound ≤ srcL.centerBound + srcR.centerBound := by
              have h := add_le_add_right_direct srcL.centerBound_nonneg srcR.centerBound
              have e : 0 + srcR.centerBound = srcR.centerBound := by ring1
              rw [e] at h; exact h
            have hA := add_le_add_right_direct (hSq.trans hC) 1
            have eR : srcL.centerBound + srcR.centerBound + 1 = M - 1 := by dsimp only [M]; ring1
            rwa [eR] at hA
          rw [hxEq, hyEq]
          change 1 ≤ M - (srcR.sample m).re
          have hSub := sub_le_sub_left_direct (hAbs.trans hLeM) M
          have eL : M - (M - 1) = 1 := by ring1
          rwa [eL] at hSub }
    exact (h1.replaceFirst eqR.symm).2.val
  exact ⟨B, ⟨hW⟩, .inl hStrictL, .inl hStrictR⟩

/-- Exact algebraic `Sidecar` for any rational constant `q`. -/
private def exactSidecar (q : Rational) : Sidecar (Coherence.exact (realPoint q)) :=
  Sidecar.ofRational (RationalSidecar.exact (realPoint q))

/-- Operational realness of any exact rational channel `q`. -/
private def exactReal (q : Rational) :
    NamedEquivalent (Coherence.exact (realPoint q)).name (Coherence.exact (realPoint q)).conj.name := by
  have same : Canonical.conj (realPoint q) = realPoint q := by
    apply Gaussian.Basic.ext
    · rfl
    · change -(0 : Rational) = 0; decide
  have cmp := CoherentNamed.conj_exact (realPoint q)
  rw [same] at cmp
  exact cmp.symm

/-- Disjointness of two subintervals `A, B` whose `m`-th iterates lie in non-adjacent regions
`0` and `2` of `ref.partition`: either `A.right < B.left` or `B.right < A.left`. -/
private def disjointOfOppositeRegions {input : Input} (ref : RefinedThreeCycle input)
    {A B : OwnedInterval} {m : Nat}
    (hA : ∀ pt : IntervalWithin.Point A.full,
      Weak (ref.partition.region (refRegion ref 0)).left (iterateChannel input.polynomial m pt.channel) ×
      Weak (iterateChannel input.polynomial m pt.channel) (ref.partition.region (refRegion ref 0)).right)
    (hB : ∀ pt : IntervalWithin.Point B.full,
      Weak (ref.partition.region (refRegion ref 2)).left (iterateChannel input.polynomial m pt.channel) ×
      Weak (iterateChannel input.polynomial m pt.channel) (ref.partition.region (refRegion ref 2)).right) :
    Strict A.right B.left ⊕ Strict B.right A.left := by
  let gapStrict := ref.partition.nonAdjacentStrict (i := ⟨0, by decide⟩) (j := ⟨2, by decide⟩) (by decide)
  have noCommon : ∀ (x : CoherentNamed), Sidecar x → NamedEquivalent x.name x.conj.name →
      Weak A.left x → Weak x A.right → Weak B.left x → Weak x B.right → False := fun x xOwn xR hAL hAR hBL hBR => by
    let bA := hA ⟨x, xOwn, xR, hAL, hAR⟩
    let bB := hB ⟨x, xOwn, xR, hBL, hBR⟩
    cases hF : ref.isForward with
    | true =>
      have h0 : refRegion ref 0 = ⟨0, by decide⟩ := by unfold refRegion; rw [hF]; rfl
      have h2 : refRegion ref 2 = ⟨2, by decide⟩ := by unfold refRegion; rw [hF]; rfl
      rw [h0] at bA; rw [h2] at bB
      let sep := Entropy.separationOfNonAdjacent bA.2 gapStrict bB.1
      cases sep.val.order with
      | inl lt => exact lt.false_of_self
      | inr lt => exact lt.false_of_self
    | false =>
      have h0 : refRegion ref 0 = ⟨2, by decide⟩ := by unfold refRegion; rw [hF]; rfl
      have h2 : refRegion ref 2 = ⟨0, by decide⟩ := by unfold refRegion; rw [hF]; rfl
      rw [h0] at bA; rw [h2] at bB
      let sep := Entropy.separationOfNonAdjacent bB.2 gapStrict bA.1
      cases sep.val.order with
      | inl lt => exact lt.false_of_self
      | inr lt => exact lt.false_of_self
  match (Sidecar.compareOrder A.rightOwner B.leftOwner A.rightReal B.leftReal).order with
  | .inr (.inl hLt) => exact .inl hLt
  | .inl hEq =>
    exact False.elim (noCommon A.right A.rightOwner A.rightReal (.inl A.order) (.inr (NamedEquivalent.refl _))
      (.inr hEq.symm) (.inl (B.order.replaceFirst hEq.symm).2.val))
  | .inr (.inr hGt) =>
    match (Sidecar.compareOrder B.rightOwner A.leftOwner B.rightReal A.leftReal).order with
    | .inr (.inl hLt2) => exact .inr hLt2
    | .inl hEq2 =>
      exact False.elim (noCommon A.left A.leftOwner A.leftReal (.inr (NamedEquivalent.refl _)) (.inl A.order)
        (.inl (B.order.replaceSecond hEq2).2.val) (.inr hEq2.symm))
    | .inr (.inr hGt2) =>
      match (Sidecar.compareOrder A.leftOwner B.leftOwner A.leftReal B.leftReal).order with
      | .inr (.inl hALBL) =>
        exact False.elim (noCommon B.left B.leftOwner B.leftReal (.inl hALBL) (.inl hGt)
          (.inr (NamedEquivalent.refl _)) (.inl B.order))
      | .inl hEqL =>
        exact False.elim (noCommon B.left B.leftOwner B.leftReal (.inr hEqL) (.inl hGt)
          (.inr (NamedEquivalent.refl _)) (.inl B.order))
      | .inr (.inr hBLAL) =>
        exact False.elim (noCommon A.left A.leftOwner A.leftReal (.inr (NamedEquivalent.refl _)) (.inl A.order)
          (.inl hBLAL) (.inl hGt2))

/-- Build the two fixed length-5 distinguishing chains `chainBlock0` (visits `0` at step 2) and
`chainBlock1` (visits `2` at step 2), both starting in `R0` and ending at `R0`. -/
def buildBlockChains {input : Input} (ref : RefinedThreeCycle input) :
    let R0 := ref.partition.region (refRegion ref 0)
    ((S0 : IntervalWithin R0.left R0.right) ×
     LinkChain input.polynomial 5 (ownedOfWithin S0) R0 ×
     PLift (∀ pt : IntervalWithin.Point (ownedOfWithin S0).full,
       Weak R0.left (iterateChannel input.polynomial 2 pt.channel) ×
       Weak (iterateChannel input.polynomial 2 pt.channel) R0.right)) ×
    ((S1 : IntervalWithin R0.left R0.right) ×
     LinkChain input.polynomial 5 (ownedOfWithin S1) R0 ×
     PLift (∀ pt : IntervalWithin.Point (ownedOfWithin S1).full,
       Weak (ref.partition.region (refRegion ref 2)).left (iterateChannel input.polynomial 2 pt.channel) ×
       Weak (iterateChannel input.polynomial 2 pt.channel) (ref.partition.region (refRegion ref 2)).right)) := by
  let R0 := ref.partition.region (refRegion ref 0)
  let p0a : Fin 3 → Fin 3 := fun i => match i with
    | ⟨0, _⟩ => refRegion ref 0 | ⟨1, _⟩ => refRegion ref 2 | ⟨2, _⟩ => refRegion ref 0
  let p0b : Fin 4 → Fin 3 := fun i => match i with
    | ⟨0, _⟩ => refRegion ref 0 | ⟨1, _⟩ => refRegion ref 1
    | ⟨2, _⟩ => refRegion ref 2 | ⟨3, _⟩ => refRegion ref 0
  have v0a : (i : Fin 2) → ref.graph.adj (p0a i.castSucc) (p0a i.succ) = true := fun i => by
    cases i with | mk v hv =>
      cases v with
      | zero => exact refRegion_edge ref (by decide) (by decide) (by decide)
      | succ v' =>
        have h0 : v' = 0 := by omega0
        subst h0; exact refRegion_edge ref (by decide) (by decide) (by decide)
  have v0b : (i : Fin 3) → ref.graph.adj (p0b i.castSucc) (p0b i.succ) = true := fun i => by
    cases i with | mk v hv =>
      cases v with
      | zero => exact refRegion_edge ref (by decide) (by decide) (by decide)
      | succ v1 =>
        cases v1 with
        | zero => exact refRegion_edge ref (by decide) (by decide) (by decide)
        | succ v2 =>
          have h0 : v2 = 0 := by omega0
          subst h0; exact refRegion_edge ref (by decide) (by decide) (by decide)
  let ⟨mid0, c0b⟩ := LinkChain.ofMarkovPath ref.graph 3 p0b v0b R0.full
  let ⟨S0, c0a⟩ := LinkChain.ofMarkovPath ref.graph 2 p0a v0a mid0
  let c0 : LinkChain input.polynomial 5 (ownedOfWithin S0) R0 := c0a.append c0b
  let p1a : Fin 3 → Fin 3 := fun i => match i with
    | ⟨0, _⟩ => refRegion ref 0 | ⟨1, _⟩ => refRegion ref 1 | ⟨2, _⟩ => refRegion ref 2
  let p1b : Fin 4 → Fin 3 := fun i => match i with
    | ⟨0, _⟩ => refRegion ref 2 | ⟨1, _⟩ => refRegion ref 0
    | ⟨2, _⟩ => refRegion ref 2 | ⟨3, _⟩ => refRegion ref 0
  have v1a : (i : Fin 2) → ref.graph.adj (p1a i.castSucc) (p1a i.succ) = true := fun i => by
    cases i with | mk v hv =>
      cases v with
      | zero => exact refRegion_edge ref (by decide) (by decide) (by decide)
      | succ v' =>
        have h0 : v' = 0 := by omega0
        subst h0; exact refRegion_edge ref (by decide) (by decide) (by decide)
  have v1b : (i : Fin 3) → ref.graph.adj (p1b i.castSucc) (p1b i.succ) = true := fun i => by
    cases i with | mk v hv =>
      cases v with
      | zero => exact refRegion_edge ref (by decide) (by decide) (by decide)
      | succ v1 =>
        cases v1 with
        | zero => exact refRegion_edge ref (by decide) (by decide) (by decide)
        | succ v2 =>
          have h0 : v2 = 0 := by omega0
          subst h0; exact refRegion_edge ref (by decide) (by decide) (by decide)
  let ⟨mid1, c1b⟩ := LinkChain.ofMarkovPath ref.graph 3 p1b v1b R0.full
  let ⟨S1, c1a⟩ := LinkChain.ofMarkovPath ref.graph 2 p1a v1a mid1
  let c1 : LinkChain input.polynomial 5 (ownedOfWithin S1) R0 := c1a.append c1b
  exact
    ⟨⟨S0, c0, ⟨fun pt =>
      let ⟨endPt, eq⟩ := c0a.mapPoint pt
      let outer := LinkChain.liftPoint (sub := mid0) endPt
      eq ▸ ⟨outer.lower, outer.upper⟩⟩⟩,
     ⟨S1, c1, ⟨fun pt =>
      let ⟨endPt, eq⟩ := c1a.mapPoint pt
      let outer := LinkChain.liftPoint (sub := mid1) endPt
      eq ▸ ⟨outer.lower, outer.upper⟩⟩⟩⟩

/-- Build the length-`(k + 2)` period-avoiding chain `0 → 1^k → 2 → 0`:
every point in `S_avoid ⊆ R0` starts in `R0` (at step `0`) and visits `R2` at step `k + 1`. -/
def buildAvoidChain {input : Input} (ref : RefinedThreeCycle input) (k : Nat) :
    let R0 := ref.partition.region (refRegion ref 0)
    (sub : IntervalWithin R0.left R0.right) ×
    LinkChain input.polynomial (k + 2) (ownedOfWithin sub) R0 ×
    PLift (∀ pt : IntervalWithin.Point (ownedOfWithin sub).full,
      Weak (ref.partition.region (refRegion ref 2)).left
        (iterateChannel input.polynomial (k + 1) pt.channel) ×
      Weak (iterateChannel input.polynomial (k + 1) pt.channel)
        (ref.partition.region (refRegion ref 2)).right) := by
  let R0 := ref.partition.region (refRegion ref 0)
  let pTail : Fin 2 → Fin 3 := fun i => match i with
    | ⟨0, _⟩ => refRegion ref 2 | ⟨1, _⟩ => refRegion ref 0
  have vTail : (i : Fin 1) → ref.graph.adj (pTail i.castSucc) (pTail i.succ) = true := fun i => by
    have h0 : i.val = 0 := by omega0
    have hEq : i = ⟨0, by decide⟩ := Fin.ext h0
    subst hEq; exact refRegion_edge ref (by decide) (by decide) (by decide)
  let ⟨mid2, cTail⟩ := LinkChain.ofMarkovPath ref.graph 1 pTail vTail R0.full
  let pHead : Fin (k + 2) → Fin 3 := fun i =>
    if i.val = 0 then refRegion ref 0
    else if i.val = k + 1 then refRegion ref 2
    else refRegion ref 1
  have vHead : (i : Fin (k + 1)) → ref.graph.adj (pHead i.castSucc) (pHead i.succ) = true := fun i => by
    dsimp only [pHead]
    by_cases h0 : i.val = 0
    · rw [Fin.val_castSucc, Fin.val_succ, ite_eq_left h0, ite_eq_right (by omega0 : ¬ i.val + 1 = 0)]
      by_cases hk : i.val + 1 = k + 1
      · rw [ite_eq_left hk]; exact refRegion_edge ref (by decide) (by decide) (by decide)
      · rw [ite_eq_right hk]; exact refRegion_edge ref (by decide) (by decide) (by decide)
    · rw [Fin.val_castSucc, Fin.val_succ, ite_eq_right h0, ite_eq_right (by omega0 : ¬ i.val = k + 1),
          ite_eq_right (by omega0 : ¬ i.val + 1 = 0)]
      by_cases hk : i.val + 1 = k + 1
      · rw [ite_eq_left hk]; exact refRegion_edge ref (by decide) (by decide) (by decide)
      · rw [ite_eq_right hk]; exact refRegion_edge ref (by decide) (by decide) (by decide)
  have hHeadLast : pHead ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = refRegion ref 2 := by
    dsimp only [pHead]; rw [ite_eq_right (by omega0), ite_eq_left rfl]
  let mid2' : IntervalWithin (ref.partition.region (pHead ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)).left
      (ref.partition.region (pHead ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)).right := hHeadLast.symm ▸ mid2
  let ⟨subHead, cHead⟩ := LinkChain.ofMarkovPath ref.graph (k + 1) pHead vHead mid2'
  have hMidEq : ownedOfWithin mid2' = ownedOfWithin mid2 := by
    have castEq : ∀ {i j : Fin 3} (h : i = j)
        (sub : IntervalWithin (ref.partition.region i).left (ref.partition.region i).right),
        ownedOfWithin (h ▸ sub : IntervalWithin (ref.partition.region j).left (ref.partition.region j).right) =
          ownedOfWithin sub := fun h sub => by subst h; rfl
    exact castEq hHeadLast.symm mid2
  let cHead0 : LinkChain input.polynomial (k + 1) (ownedOfWithin subHead) (ownedOfWithin mid2) :=
    hMidEq ▸ cHead
  let cFull : LinkChain input.polynomial (k + 2) (ownedOfWithin subHead) R0 := cHead0.append cTail
  exact ⟨subHead, cFull, ⟨fun pt =>
    let ⟨endPt, eq⟩ := cHead0.mapPoint pt
    let outer := LinkChain.liftPoint (sub := mid2) endPt
    eq ▸ ⟨outer.lower, outer.upper⟩⟩⟩

/-- State of a contracting `LinkChain` inside a rational bracket `bracket`. -/
structure BoxedChain {input : Input} (ref : RefinedThreeCycle input) (len : Nat) : Type 2 where
  /-- Current algebraic subinterval `J ⊆ R0`. -/
  interval : OwnedInterval
  /-- `J` lies inside `R0`. -/
  inR0 : Weak (ref.partition.region (refRegion ref 0)).left interval.left ×
         Weak interval.right (ref.partition.region (refRegion ref 0)).right
  /-- Current rational enclosing bracket `[u, v]`. -/
  bracket : Bounds
  /-- `J` lies inside `bracket`. -/
  inBracket : Weak (Coherence.exact (realPoint bracket.lower)) interval.left ×
              Weak interval.right (Coherence.exact (realPoint bracket.upper))
  /-- Certified `len`-step `LinkChain` from `J` to `R0`. -/
  chain : LinkChain input.polynomial len interval (ref.partition.region (refRegion ref 0))

constructive_injectivity BoxedChain

/-- Halve the rational enclosing bracket of any `BoxedChain` in exactly `+5` synchronized steps. -/
def halveBoxedChain {input : Input} (ref : RefinedThreeCycle input) {len : Nat}
    (bc : BoxedChain ref len) :
    (next : BoxedChain ref (len + 5)) ×
    PLift (next.bracket.Refines bc.bracket ∧
      next.bracket.upper - next.bracket.lower = (bc.bracket.upper - bc.bracket.lower) / 2) ×
    (Weak bc.interval.left next.interval.left × Weak next.interval.right bc.interval.right) := by
  let blocks := buildBlockChains ref
  let S0 := blocks.1.1
  let c0 := blocks.1.2.1
  let vis0 := blocks.1.2.2.down
  let S1 := blocks.2.1
  let c1 := blocks.2.2.1
  let vis1 := blocks.2.2.2.down
  let ⟨subA, chA⟩ := bc.chain.pullback S0
  let ⟨subB, chB⟩ := bc.chain.pullback S1
  let fullA : LinkChain input.polynomial (len + 5) (ownedOfWithin subA) _ := chA.append c0
  let fullB : LinkChain input.polynomial (len + 5) (ownedOfWithin subB) _ := chB.append c1
  have hDisj : Strict subA.right subB.left ⊕ Strict subB.right subA.left :=
    disjointOfOppositeRegions ref (A := ownedOfWithin subA) (B := ownedOfWithin subB) (m := len + 2)
      (fun pt => by
        let ⟨mid, eqMid⟩ := chA.mapPoint pt
        have h2 := vis0 mid
        have hIter : iterateChannel input.polynomial 2 mid.channel =
            iterateChannel input.polynomial (len + 2) pt.channel := by
          rw [eqMid]
          have hAdd : ∀ (a b : Nat) (x : CoherentNamed),
              iterateChannel input.polynomial b (iterateChannel input.polynomial a x) =
              iterateChannel input.polynomial (a + b) x := fun a b x => by
            induction a generalizing x with
            | zero => rw [Nat.zero_add]; rfl
            | succ a' ih => rw [Nat.succ_add]; exact ih (output input.polynomial x)
          exact hAdd len 2 pt.channel
        exact hIter ▸ h2)
      (fun pt => by
        let ⟨mid, eqMid⟩ := chB.mapPoint pt
        have h2 := vis1 mid
        have hIter : iterateChannel input.polynomial 2 mid.channel =
            iterateChannel input.polynomial (len + 2) pt.channel := by
          rw [eqMid]
          have hAdd : ∀ (a b : Nat) (x : CoherentNamed),
              iterateChannel input.polynomial b (iterateChannel input.polynomial a x) =
              iterateChannel input.polynomial (a + b) x := fun a b x => by
            induction a generalizing x with
            | zero => rw [Nat.zero_add]; rfl
            | succ a' ih => rw [Nat.succ_add]; exact ih (output input.polynomial x)
          exact hAdd len 2 pt.channel
        exact hIter ▸ h2)
  let mid : Rational := midpoint bc.bracket
  let midOwn := exactSidecar mid
  let midReal := exactReal mid
  let pickOrder {L R : IntervalWithin bc.interval.left bc.interval.right}
      (cL : LinkChain input.polynomial (len + 5) (ownedOfWithin L) _)
      (cR : LinkChain input.polynomial (len + 5) (ownedOfWithin R) _)
      (hSep : Strict L.right R.left) :
      (next : BoxedChain ref (len + 5)) ×
      PLift (next.bracket.Refines bc.bracket ∧
        next.bracket.upper - next.bracket.lower = (bc.bracket.upper - bc.bracket.lower) / 2) ×
      (Weak bc.interval.left next.interval.left × Weak next.interval.right bc.interval.right) :=
    match (Sidecar.compareOrder L.rightOwner midOwn L.rightReal midReal).order with
    | .inr (.inl hLt) =>
      ⟨{ interval := ownedOfWithin L
         inR0 := ⟨(WeakThenWeak.build bc.inR0.1 L.lowerInside).bound,
                  (WeakThenWeak.build L.upperInside bc.inR0.2).bound⟩
         bracket := leftHalf bc.bracket
         inBracket := ⟨(WeakThenWeak.build bc.inBracket.1 L.lowerInside).bound, .inl hLt⟩
         chain := cL },
       ⟨⟨le_refl _, midpoint_le_upper bc.bracket⟩, leftHalf_width bc.bracket⟩,
       ⟨L.lowerInside, L.upperInside⟩⟩
    | .inl hEq =>
      ⟨{ interval := ownedOfWithin L
         inR0 := ⟨(WeakThenWeak.build bc.inR0.1 L.lowerInside).bound,
                  (WeakThenWeak.build L.upperInside bc.inR0.2).bound⟩
         bracket := leftHalf bc.bracket
         inBracket := ⟨(WeakThenWeak.build bc.inBracket.1 L.lowerInside).bound, .inr hEq⟩
         chain := cL },
       ⟨⟨le_refl _, midpoint_le_upper bc.bracket⟩, leftHalf_width bc.bracket⟩,
       ⟨L.lowerInside, L.upperInside⟩⟩
    | .inr (.inr hGt) =>
      ⟨{ interval := ownedOfWithin R
         inR0 := ⟨(WeakThenWeak.build bc.inR0.1 R.lowerInside).bound,
                  (WeakThenWeak.build R.upperInside bc.inR0.2).bound⟩
         bracket := rightHalf bc.bracket
         inBracket := ⟨.inl (hGt.trans hSep), (WeakThenWeak.build R.upperInside bc.inBracket.2).bound⟩
         chain := cR },
       ⟨⟨lower_le_midpoint bc.bracket, le_refl _⟩, rightHalf_width bc.bracket⟩,
       ⟨R.lowerInside, R.upperInside⟩⟩
  match hDisj with
  | .inl hAB => exact pickOrder fullA fullB hAB
  | .inr hBA => exact pickOrder fullB fullA hBA

/-- Shared approach box at level `k` (`5 * k` steps, rational bracket width `W_0 / 2 ^ k`). -/
def sharedApproachBox {input : Input} (ref : RefinedThreeCycle input) :
    (k : Nat) → BoxedChain ref (5 * k)
  | 0 =>
    let R0 := ref.partition.region (refRegion ref 0)
    let enc := rationalEnclosure R0
    { interval := R0
      inR0 := ⟨.inr (NamedEquivalent.refl _), .inr (NamedEquivalent.refl _)⟩
      bracket := enc.1
      inBracket := ⟨enc.2.2.1, enc.2.2.2⟩
      chain := .nil R0 }
  | k + 1 =>
    let prev := sharedApproachBox ref k
    let stepped := (halveBoxedChain ref prev).1
    (show 5 * k + 5 = 5 * (k + 1) by omega0) ▸ stepped

/-- Transporting `BoxedChain` along a length equality preserves its rational bracket. -/
private theorem boxedChain_cast_bracket {input : Input} {ref : RefinedThreeCycle input} {m n : Nat}
    (h : m = n) (bc : BoxedChain ref m) :
    (h ▸ bc).bracket = bc.bracket := by
  subst h; rfl

/-- Transporting `BoxedChain` along a length equality preserves its algebraic interval. -/
private theorem boxedChain_cast_interval {input : Input} {ref : RefinedThreeCycle input} {m n : Nat}
    (h : m = n) (bc : BoxedChain ref m) :
    (h ▸ bc).interval = bc.interval := by
  subst h; rfl

/-- `ownedOfWithin` recovers an `OwnedInterval` wrapped in `IntervalWithin`. -/
private theorem ownedOfWithin_mk {a b : CoherentNamed} (I : OwnedInterval)
    (hL : Weak a I.left) (hR : Weak I.right b) :
    ownedOfWithin { left := I.left, right := I.right, order := I.order,
                    leftOwner := I.leftOwner, rightOwner := I.rightOwner,
                    leftReal := I.leftReal, rightReal := I.rightReal,
                    lowerInside := hL, upperInside := hR } = I := by
  cases I; rfl

/-- Exact width formula for `sharedApproachBox ref k`. -/
theorem sharedApproachBox_width {input : Input} (ref : RefinedThreeCycle input) :
    (k : Nat) →
    (sharedApproachBox ref k).bracket.upper - (sharedApproachBox ref k).bracket.lower =
      ((sharedApproachBox ref 0).bracket.upper - (sharedApproachBox ref 0).bracket.lower) /
        (2 : Rational) ^ k
  | 0 => by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have h1 : ((2 : Rational) ^ 0)⁻¹ = 1 := by decide
    rw [h1]; ring1
  | k + 1 => by
    have ih := sharedApproachBox_width ref k
    let prev := sharedApproachBox ref k
    have hStep := (halveBoxedChain ref prev).2.1.down.2
    have hEq : (sharedApproachBox ref (k + 1)).bracket = (halveBoxedChain ref prev).1.bracket :=
      boxedChain_cast_bracket (show 5 * k + 5 = 5 * (k + 1) by omega0) (halveBoxedChain ref prev).1
    rw [hEq, hStep, ih, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct, inv_two_pow_succ]
    ring1

/-- Transporting an `IntervalWithin.Point` along an `OwnedInterval` equality preserves its channel. -/
private theorem point_cast_channel {I J : OwnedInterval} (h : I = J) (pt : IntervalWithin.Point I.full) :
    (h ▸ pt : IntervalWithin.Point J.full).channel = pt.channel := by
  subst h; rfl

/-- Single-stage advance of a `BoxedChain` along bit `bit : Bool`, bundled with its refinement and
pointwise visit guarantees so the pullback chain is built once and shared everywhere. -/
private def stageAdvance {input : Input} (ref : RefinedThreeCycle input) (k : Nat) (bit : Bool)
    (prev : BoxedChain ref (stageStart3 k)) :
    (next : BoxedChain ref (stageStart3 (k + 1))) ×
    (PLift (next.bracket.Refines prev.bracket ∧
      next.bracket.upper - next.bracket.lower = (prev.bracket.upper - prev.bracket.lower) / 2) ×
     (Weak prev.interval.left next.interval.left × Weak next.interval.right prev.interval.right)) ×
    PLift (∀ pt : IntervalWithin.Point next.interval.full,
      let R0 := ref.partition.region (refRegion ref 0)
      let R2 := ref.partition.region (refRegion ref 2)
      let appB := (sharedApproachBox ref (k + 1)).bracket
      (Weak (Coherence.exact (realPoint appB.lower)) (iterateChannel input.polynomial (approachIndex3 k) pt.channel) ×
       Weak (iterateChannel input.polynomial (approachIndex3 k) pt.channel) (Coherence.exact (realPoint appB.upper))) ×
      (Weak (if bit then R2.left else R0.left) (iterateChannel input.polynomial (divergeIndex3 k) pt.channel) ×
       Weak (iterateChannel input.polynomial (divergeIndex3 k) pt.channel) (if bit then R2.right else R0.right)) ×
      (Weak R0.left (iterateChannel input.polynomial (avoidIndex3 k) pt.channel) ×
       Weak (iterateChannel input.polynomial (avoidIndex3 k) pt.channel) R0.right) ×
      (Weak R2.left (iterateChannel input.polynomial (avoidIndex3 k + (k + 1)) pt.channel) ×
       Weak (iterateChannel input.polynomial (avoidIndex3 k + (k + 1)) pt.channel) R2.right)) := by
  let h1 := halveBoxedChain ref prev
  let bc1 := h1.1
  let app := sharedApproachBox ref (k + 1)
  let appSub : IntervalWithin (ref.partition.region (refRegion ref 0)).left
      (ref.partition.region (refRegion ref 0)).right :=
    { left := app.interval.left, right := app.interval.right
      order := app.interval.order
      leftOwner := app.interval.leftOwner, rightOwner := app.interval.rightOwner
      leftReal := app.interval.leftReal, rightReal := app.interval.rightReal
      lowerInside := app.inR0.1, upperInside := app.inR0.2 }
  let ⟨sub2, ch2⟩ := bc1.chain.pullback appSub
  let ch2' : LinkChain input.polynomial (stageStart3 k + 5) (ownedOfWithin sub2) app.interval :=
    ownedOfWithin_mk app.interval app.inR0.1 app.inR0.2 ▸ ch2
  let bc2 : BoxedChain ref (stageStart3 k + 5 + 5 * (k + 1)) :=
    { interval := ownedOfWithin sub2
      inR0 := ⟨(WeakThenWeak.build bc1.inR0.1 sub2.lowerInside).bound,
               (WeakThenWeak.build sub2.upperInside bc1.inR0.2).bound⟩
      bracket := bc1.bracket
      inBracket := ⟨(WeakThenWeak.build bc1.inBracket.1 sub2.lowerInside).bound,
                    (WeakThenWeak.build sub2.upperInside bc1.inBracket.2).bound⟩
      chain := ch2'.append app.chain }
  let blocks := buildBlockChains ref
  let av := buildAvoidChain ref k
  have hArith : stageStart3 k + 5 + 5 * (k + 1) + 5 + (k + 2) = stageStart3 (k + 1) := by
    change stageStart3 k + 5 + 5 * (k + 1) + 5 + (k + 2) = stageStart3 k + stageLen3 k
    unfold stageLen3; omega0
  have hIterAdd : ∀ (a b : Nat) (x : CoherentNamed),
      iterateChannel input.polynomial b (iterateChannel input.polynomial a x) =
      iterateChannel input.polynomial (a + b) x := fun a b x => by
    induction a generalizing x with
    | zero => rw [Nat.zero_add]; rfl
    | succ a' ih => rw [Nat.succ_add]; exact ih (output input.polynomial x)
  let buildFrom (sub3 : IntervalWithin bc2.interval.left bc2.interval.right)
      (blkSub : IntervalWithin (ref.partition.region (refRegion ref 0)).left
        (ref.partition.region (refRegion ref 0)).right)
      (ch3 : LinkChain input.polynomial (stageStart3 k + 5 + 5 * (k + 1))
        (ownedOfWithin sub3) (ownedOfWithin blkSub))
      (blkChain : LinkChain input.polynomial 5 (ownedOfWithin blkSub) (ref.partition.region (refRegion ref 0)))
      (divL divR : CoherentNamed)
      (hBlkDiv : ∀ pt : IntervalWithin.Point (ownedOfWithin blkSub).full,
        Weak divL (iterateChannel input.polynomial 2 pt.channel) ×
        Weak (iterateChannel input.polynomial 2 pt.channel) divR) :
      (next : BoxedChain ref (stageStart3 (k + 1))) ×
      (PLift (next.bracket.Refines prev.bracket ∧
        next.bracket.upper - next.bracket.lower = (prev.bracket.upper - prev.bracket.lower) / 2) ×
       (Weak prev.interval.left next.interval.left × Weak next.interval.right prev.interval.right)) ×
      PLift (∀ pt : IntervalWithin.Point next.interval.full,
        let R0 := ref.partition.region (refRegion ref 0)
        let R2 := ref.partition.region (refRegion ref 2)
        let appB := (sharedApproachBox ref (k + 1)).bracket
        (Weak (Coherence.exact (realPoint appB.lower))
           (iterateChannel input.polynomial (approachIndex3 k) pt.channel) ×
         Weak (iterateChannel input.polynomial (approachIndex3 k) pt.channel)
           (Coherence.exact (realPoint appB.upper))) ×
        (Weak divL (iterateChannel input.polynomial (divergeIndex3 k) pt.channel) ×
         Weak (iterateChannel input.polynomial (divergeIndex3 k) pt.channel) divR) ×
        (Weak R0.left (iterateChannel input.polynomial (avoidIndex3 k) pt.channel) ×
         Weak (iterateChannel input.polynomial (avoidIndex3 k) pt.channel) R0.right) ×
        (Weak R2.left (iterateChannel input.polynomial (avoidIndex3 k + (k + 1)) pt.channel) ×
         Weak (iterateChannel input.polynomial (avoidIndex3 k + (k + 1)) pt.channel) R2.right)) := by
    let bc3 : BoxedChain ref (stageStart3 k + 5 + 5 * (k + 1) + 5) :=
      { interval := ownedOfWithin sub3
        inR0 := ⟨(WeakThenWeak.build bc2.inR0.1 sub3.lowerInside).bound,
                 (WeakThenWeak.build sub3.upperInside bc2.inR0.2).bound⟩
        bracket := bc2.bracket
        inBracket := ⟨(WeakThenWeak.build bc2.inBracket.1 sub3.lowerInside).bound,
                      (WeakThenWeak.build sub3.upperInside bc2.inBracket.2).bound⟩
        chain := ch3.append blkChain }
    let ⟨sub4, ch4⟩ := bc3.chain.pullback av.1
    let bc4 : BoxedChain ref (stageStart3 k + 5 + 5 * (k + 1) + 5 + (k + 2)) :=
      { interval := ownedOfWithin sub4
        inR0 := ⟨(WeakThenWeak.build bc3.inR0.1 sub4.lowerInside).bound,
                 (WeakThenWeak.build sub4.upperInside bc3.inR0.2).bound⟩
        bracket := bc3.bracket
        inBracket := ⟨(WeakThenWeak.build bc3.inBracket.1 sub4.lowerInside).bound,
                      (WeakThenWeak.build sub4.upperInside bc3.inBracket.2).bound⟩
        chain := ch4.append av.2.1 }
    let next : BoxedChain ref (stageStart3 (k + 1)) := hArith ▸ bc4
    have hNextB : next.bracket = bc1.bracket := boxedChain_cast_bracket hArith bc4
    have hNextI : next.interval = ownedOfWithin sub4 := boxedChain_cast_interval hArith bc4
    have hSubL : Weak prev.interval.left sub4.left :=
      (WeakThenWeak.build h1.2.2.1
        (WeakThenWeak.build sub2.lowerInside
          (WeakThenWeak.build sub3.lowerInside sub4.lowerInside).bound).bound).bound
    have hSubR : Weak sub4.right prev.interval.right :=
      (WeakThenWeak.build sub4.upperInside
        (WeakThenWeak.build sub3.upperInside
          (WeakThenWeak.build sub2.upperInside h1.2.2.2).bound).bound).bound
    refine ⟨next, ?_, ⟨fun pt => ?_⟩⟩
    · rw [hNextB, hNextI]
      exact ⟨h1.2.1, ⟨hSubL, hSubR⟩⟩
    · let pt4 : IntervalWithin.Point (ownedOfWithin sub4).full := hNextI ▸ pt
      have hChEq : pt4.channel = pt.channel := point_cast_channel hNextI pt
      let ⟨ptAv, eqAv⟩ := ch4.mapPoint pt4
      have hAv0 : Weak (ref.partition.region (refRegion ref 0)).left
            (iterateChannel input.polynomial (avoidIndex3 k) pt.channel) ×
          Weak (iterateChannel input.polynomial (avoidIndex3 k) pt.channel)
            (ref.partition.region (refRegion ref 0)).right := by
        let outer := LinkChain.liftPoint (sub := av.1) ptAv
        have hEq : ptAv.channel = iterateChannel input.polynomial (avoidIndex3 k) pt.channel := by
          rw [eqAv, hChEq]; rfl
        exact hEq ▸ ⟨outer.lower, outer.upper⟩
      have hAv2 : Weak (ref.partition.region (refRegion ref 2)).left
            (iterateChannel input.polynomial (avoidIndex3 k + (k + 1)) pt.channel) ×
          Weak (iterateChannel input.polynomial (avoidIndex3 k + (k + 1)) pt.channel)
            (ref.partition.region (refRegion ref 2)).right := by
        have h2 := av.2.2.down ptAv
        have hEq : iterateChannel input.polynomial (k + 1) ptAv.channel =
            iterateChannel input.polynomial (avoidIndex3 k + (k + 1)) pt.channel := by
          rw [eqAv, hChEq]; exact hIterAdd (avoidIndex3 k) (k + 1) pt.channel
        exact hEq ▸ h2
      let pt3 : IntervalWithin.Point (ownedOfWithin sub3).full := LinkChain.liftPoint (sub := sub4) pt4
      let ⟨ptBlk, eqBlk⟩ := ch3.mapPoint pt3
      have hDiv : Weak divL (iterateChannel input.polynomial (divergeIndex3 k) pt.channel) ×
          Weak (iterateChannel input.polynomial (divergeIndex3 k) pt.channel) divR := by
        have h2 := hBlkDiv ptBlk
        have hEq : iterateChannel input.polynomial 2 ptBlk.channel =
            iterateChannel input.polynomial (divergeIndex3 k) pt.channel := by
          rw [eqBlk]; change iterateChannel input.polynomial 2 (iterateChannel input.polynomial _ pt4.channel) = _
          rw [hChEq]; exact hIterAdd (stageStart3 k + 5 + 5 * (k + 1)) 2 pt.channel
        exact hEq ▸ h2
      let pt2 : IntervalWithin.Point (ownedOfWithin sub2).full := LinkChain.liftPoint (sub := sub3) pt3
      let ⟨ptApp, eqApp⟩ := ch2.mapPoint pt2
      have hApp : Weak (Coherence.exact (realPoint app.bracket.lower))
            (iterateChannel input.polynomial (approachIndex3 k) pt.channel) ×
          Weak (iterateChannel input.polynomial (approachIndex3 k) pt.channel)
            (Coherence.exact (realPoint app.bracket.upper)) := by
        have hEq : ptApp.channel = iterateChannel input.polynomial (approachIndex3 k) pt.channel := by
          rw [eqApp]; change iterateChannel input.polynomial _ pt4.channel = _; rw [hChEq]; rfl
        exact hEq ▸ ⟨(WeakThenWeak.build app.inBracket.1 ptApp.lower).bound,
                     (WeakThenWeak.build ptApp.upper app.inBracket.2).bound⟩
      exact ⟨hApp, hDiv, hAv0, hAv2⟩
  cases bit with
  | true =>
    let ⟨sub3, ch3⟩ := bc2.chain.pullback blocks.2.1
    exact buildFrom sub3 blocks.2.1 ch3 blocks.2.2.1
      (ref.partition.region (refRegion ref 2)).left (ref.partition.region (refRegion ref 2)).right
      blocks.2.2.2.down
  | false =>
    let ⟨sub3, ch3⟩ := bc2.chain.pullback blocks.1.1
    exact buildFrom sub3 blocks.1.1 ch3 blocks.1.2.1
      (ref.partition.region (refRegion ref 0)).left (ref.partition.region (refRegion ref 0)).right
      blocks.1.2.2.down

/-- Synchronized stage-`k` `BoxedChain` for bitstream `σ : Nat → Bool` on `ref`. -/
def stageBoxedChain {input : Input} (ref : RefinedThreeCycle input) (σ : Nat → Bool) :
    (k : Nat) → BoxedChain ref (stageStart3 k)
  | 0 => sharedApproachBox ref 0
  | k + 1 => (stageAdvance ref k (σ k) (stageBoxedChain ref σ k)).1

/-- Helper: `stageBoxedChain ref σ (k + 1)` refines both the bracket and algebraic interval of stage `k`. -/
private def stageBoxedChain_step {input : Input} (ref : RefinedThreeCycle input) (σ : Nat → Bool) (k : Nat) :
    let prev := stageBoxedChain ref σ k
    let next := stageBoxedChain ref σ (k + 1)
    PLift (next.bracket.Refines prev.bracket ∧
      next.bracket.upper - next.bracket.lower = (prev.bracket.upper - prev.bracket.lower) / 2) ×
    (Weak prev.interval.left next.interval.left × Weak next.interval.right prev.interval.right) :=
  (stageAdvance ref k (σ k) (stageBoxedChain ref σ k)).2.1

/-- Nested algebraic interval containment: stage `k + d` lies inside stage `k`'s `OwnedInterval`. -/
private def stageBoxedChain_nested {input : Input} (ref : RefinedThreeCycle input) (σ : Nat → Bool)
    (k : Nat) : (d : Nat) →
    Weak (stageBoxedChain ref σ k).interval.left (stageBoxedChain ref σ (k + d)).interval.left ×
    Weak (stageBoxedChain ref σ (k + d)).interval.right (stageBoxedChain ref σ k).interval.right
  | 0 => ⟨.inr (NamedEquivalent.refl _), .inr (NamedEquivalent.refl _)⟩
  | d + 1 =>
    let ih := stageBoxedChain_nested ref σ k d
    let st := (stageBoxedChain_step ref σ (k + d)).2
    ⟨(WeakThenWeak.build ih.1 st.1).bound, (WeakThenWeak.build st.2 ih.2).bound⟩

/-- Package `stageBoxedChain ref σ` as a contracting `RationalTower`. -/
def refinedTower {input : Input} (ref : RefinedThreeCycle input) (σ : Nat → Bool) : RationalTower :=
  { initial := (sharedApproachBox ref 0).bracket
    bracket := fun k => (stageBoxedChain ref σ k).bracket
    zero_eq := rfl
    nested := fun k => (stageBoxedChain_step ref σ k).1.down.1
    width_eq := fun k => by
      induction k with
      | zero =>
        dsimp only [stageBoxedChain]
        rw [Fraction.Field.div_eq_mul_inv_direct]
        have h1 : ((2 : Rational) ^ 0)⁻¹ = 1 := by decide
        rw [h1]; ring1
      | succ k ih =>
        have hStep := (stageBoxedChain_step ref σ k).1.down.2
        rw [hStep, ih, Fraction.Field.div_eq_mul_inv_direct,
            Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct, inv_two_pow_succ]
        ring1 }

private def stageWitness {input : Input} (ref : RefinedThreeCycle input) (σ : Nat → Bool) (m : Nat) :
    CoherentNamed :=
  (stageBoxedChain ref σ m).interval.left

private def stageWitness_in_stage {input : Input} (ref : RefinedThreeCycle input) (σ : Nat → Bool)
    {k m : Nat} (_hkm : k + 1 ≤ m) :
    IntervalWithin.Point (stageBoxedChain ref σ (k + 1)).interval.full := by
  let nest := stageBoxedChain_nested ref σ (k + 1) (m - (k + 1))
  let ptD := LinkChain.leftPoint (stageBoxedChain ref σ ((k + 1) + (m - (k + 1)))).interval
  exact
    ⟨ptD.channel, ptD.owner, ptD.real,
     (WeakThenWeak.build nest.1 ptD.lower).bound,
     (WeakThenWeak.build ptD.upper nest.2).bound⟩

private theorem stageWitness_in_stage_channel {input : Input} (ref : RefinedThreeCycle input) (σ : Nat → Bool)
    {k m : Nat} (hkm : k + 1 ≤ m) :
    (stageWitness_in_stage ref σ hkm).channel = stageWitness ref σ m := by
  dsimp only [stageWitness_in_stage, LinkChain.leftPoint, stageWitness]
  exact congrArg (fun n => (stageBoxedChain ref σ n).interval.left) (Nat.add_sub_of_le hkm)

/-- Pointwise visit guarantees at stage `k` for ANY point in `(stageBoxedChain ref σ (k + 1)).interval`. -/
private def stageVisits {input : Input} (ref : RefinedThreeCycle input) (σ : Nat → Bool) (k : Nat)
    (pt : IntervalWithin.Point (stageBoxedChain ref σ (k + 1)).interval.full) :
    let R0 := ref.partition.region (refRegion ref 0)
    let R2 := ref.partition.region (refRegion ref 2)
    let appB := (sharedApproachBox ref (k + 1)).bracket
    (Weak (Coherence.exact (realPoint appB.lower)) (iterateChannel input.polynomial (approachIndex3 k) pt.channel) ×
     Weak (iterateChannel input.polynomial (approachIndex3 k) pt.channel) (Coherence.exact (realPoint appB.upper))) ×
    (Weak (if σ k then R2.left else R0.left) (iterateChannel input.polynomial (divergeIndex3 k) pt.channel) ×
     Weak (iterateChannel input.polynomial (divergeIndex3 k) pt.channel) (if σ k then R2.right else R0.right)) ×
    (Weak R0.left (iterateChannel input.polynomial (avoidIndex3 k) pt.channel) ×
     Weak (iterateChannel input.polynomial (avoidIndex3 k) pt.channel) R0.right) ×
    (Weak R2.left (iterateChannel input.polynomial (avoidIndex3 k + (k + 1)) pt.channel) ×
     Weak (iterateChannel input.polynomial (avoidIndex3 k + (k + 1)) pt.channel) R2.right) :=
  (stageAdvance ref k (σ k) (stageBoxedChain ref σ k)).2.2.down pt

/-- Lift all four stage-`k` visit guarantees to the productive channel `(refinedTower ref σ).channel`! -/
def refinedChannel_visits {input : Input} (ref : RefinedThreeCycle input) (σ : Nat → Bool) (k : Nat) :
    let x := (refinedTower ref σ).channel
    let R0 := ref.partition.region (refRegion ref 0)
    let R2 := ref.partition.region (refRegion ref 2)
    let appB := (sharedApproachBox ref (k + 1)).bracket
    (ApproxLe (Coherence.exact (realPoint appB.lower)) (iterateChannel input.polynomial (approachIndex3 k) x) ×
     ApproxLe (iterateChannel input.polynomial (approachIndex3 k) x) (Coherence.exact (realPoint appB.upper))) ×
    (ApproxLe (if σ k then R2.left else R0.left) (iterateChannel input.polynomial (divergeIndex3 k) x) ×
     ApproxLe (iterateChannel input.polynomial (divergeIndex3 k) x) (if σ k then R2.right else R0.right)) ×
    (ApproxLe R0.left (iterateChannel input.polynomial (avoidIndex3 k) x) ×
     ApproxLe (iterateChannel input.polynomial (avoidIndex3 k) x) R0.right) ×
    (ApproxLe R2.left (iterateChannel input.polynomial (avoidIndex3 k + (k + 1)) x) ×
     ApproxLe (iterateChannel input.polynomial (avoidIndex3 k + (k + 1)) x) R2.right) := by
  let t := refinedTower ref σ
  let z := stageWitness ref σ
  have zReal : ∀ m, NamedEquivalent (z m).name (z m).conj.name :=
    fun m => (stageBoxedChain ref σ m).interval.leftReal
  have zInB : ∀ m, k + 1 ≤ m →
      ApproxLe (Coherence.exact (realPoint (t.bracket m).lower)) (z m) ×
      ApproxLe (z m) (Coherence.exact (realPoint (t.bracket m).upper)) := fun m _ =>
    let bc := stageBoxedChain ref σ m
    ⟨RealOrder.ApproxLe.ofWeak bc.inBracket.1,
     RealOrder.ApproxLe.ofWeak (WeakThenWeak.build (.inl bc.interval.order) bc.inBracket.2).bound⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact approxLe_iterate_of_witnesses input.polynomial t (approachIndex3 k) (k + 1) _ _ z zReal zInB
      (fun m hm => by
        let v := (stageVisits ref σ k (stageWitness_in_stage ref σ hm)).1
        have hCh : (stageWitness_in_stage ref σ hm).channel = z m := stageWitness_in_stage_channel ref σ hm
        rw [← hCh]
        exact ⟨RealOrder.ApproxLe.ofWeak v.1, RealOrder.ApproxLe.ofWeak v.2⟩)
  · exact approxLe_iterate_of_witnesses input.polynomial t (divergeIndex3 k) (k + 1) _ _ z zReal zInB
      (fun m hm => by
        let v := (stageVisits ref σ k (stageWitness_in_stage ref σ hm)).2.1
        have hCh : (stageWitness_in_stage ref σ hm).channel = z m := stageWitness_in_stage_channel ref σ hm
        rw [← hCh]
        exact ⟨RealOrder.ApproxLe.ofWeak v.1, RealOrder.ApproxLe.ofWeak v.2⟩)
  · exact approxLe_iterate_of_witnesses input.polynomial t (avoidIndex3 k) (k + 1) _ _ z zReal zInB
      (fun m hm => by
        let v := (stageVisits ref σ k (stageWitness_in_stage ref σ hm)).2.2.1
        have hCh : (stageWitness_in_stage ref σ hm).channel = z m := stageWitness_in_stage_channel ref σ hm
        rw [← hCh]
        exact ⟨RealOrder.ApproxLe.ofWeak v.1, RealOrder.ApproxLe.ofWeak v.2⟩)
  · exact approxLe_iterate_of_witnesses input.polynomial t (avoidIndex3 k + (k + 1)) (k + 1) _ _ z zReal zInB
      (fun m hm => by
        let v := (stageVisits ref σ k (stageWitness_in_stage ref σ hm)).2.2.2
        have hCh : (stageWitness_in_stage ref σ hm).channel = z m := stageWitness_in_stage_channel ref σ hm
        rw [← hCh]
        exact ⟨RealOrder.ApproxLe.ofWeak v.1, RealOrder.ApproxLe.ofWeak v.2⟩)

/-- `(refinedTower ref σ).channel` lies inside `[ref.partition.hullLower, ref.partition.hullUpper]`. -/
def refinedChannel_inHull {input : Input} (ref : RefinedThreeCycle input) (σ : Nat → Bool) :
    ApproxLe ref.partition.hullLower (refinedTower ref σ).channel ×
    ApproxLe (refinedTower ref σ).channel ref.partition.hullUpper := by
  let t := refinedTower ref σ
  let z := stageWitness ref σ
  have zReal : ∀ m, NamedEquivalent (z m).name (z m).conj.name :=
    fun m => (stageBoxedChain ref σ m).interval.leftReal
  have zInB : ∀ m, 0 ≤ m →
      ApproxLe (Coherence.exact (realPoint (t.bracket m).lower)) (z m) ×
      ApproxLe (z m) (Coherence.exact (realPoint (t.bracket m).upper)) := fun m _ =>
    let bc := stageBoxedChain ref σ m
    ⟨RealOrder.ApproxLe.ofWeak bc.inBracket.1,
     RealOrder.ApproxLe.ofWeak (WeakThenWeak.build (.inl bc.interval.order) bc.inBracket.2).bound⟩
  let rHull := ref.partition.regionInHull (refRegion ref 0)
  exact approxLe_iterate_of_witnesses input.polynomial t 0 0
    ref.partition.hullLower ref.partition.hullUpper z zReal zInB
    (fun m _ =>
      let bc := stageBoxedChain ref σ m
      ⟨RealOrder.ApproxLe.ofWeak (WeakThenWeak.build rHull.1 bc.inR0.1).bound,
       RealOrder.ApproxLe.ofWeak (WeakThenWeak.build
         (WeakThenWeak.build (.inl bc.interval.order) bc.inR0.2).bound rHull.2).bound⟩)

end Purelib.Dynamics.Interval.Chaos
end
