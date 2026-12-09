module

public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.ApproxLe
public import Purelib.Approximation.Gaussian.Name.RealInterval
public import Purelib.Data.Rat.Interval.Bounds
public import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Sequence.Name.Exact
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Half
import Purelib.Data.Rat.Interval.Refinement
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Real channels from nested contracting rational intervals -/

public section
namespace Purelib.Data.CCL.Name

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Rational.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (ApproxLe Strict)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Geometric.QuarterRadius

/-- A finite-stage rational interval calculation with a geometric squared-width bound.

The initial enclosure supplies the common bound on all samples. A calculation
that reaches an exact point may return that singleton at every later stage. -/
structure RealBracket where
  /-- The initial rational enclosure. -/
  initial : Interval.Bounds
  /-- The interval returned by a finite number of refinement steps. -/
  interval : Nat → Interval.Bounds
  /-- The first interval fits in the initial enclosure. -/
  startsInside : (interval 0).Refines initial
  /-- Each step preserves both previous endpoint bounds. -/
  nested : ∀ k, (interval (k + 1)).Refines (interval k)
  /-- The displayed interval width pays the geometric movement allowance. -/
  contracts : ∀ k, (interval k).width ^ 2 ≤ quarterRadius (initial.width ^ 2) k

constructive_injectivity RealBracket

namespace RealBracket

/-- Form a real bracket from nested intervals whose width at least halves at each step.

A singleton may persist after an exact hit. The same calculation gives the
quarter-power squared-width bound for both exact and still-refining stages. -/
@[expose] def ofHalving (interval : Nat → Interval.Bounds)
    (nested : ∀ k, (interval (k + 1)).Refines (interval k))
    (half : ∀ k, (interval (k + 1)).width ≤ (interval k).width / 2) : RealBracket where
  initial := interval 0
  interval := interval
  startsInside := ⟨le_rfl, le_rfl⟩
  nested := nested
  contracts k := by
    induction k with
    | zero => rw [quarterRadius_eq_mul_pow, pow_zero, Fraction.Field.mul_one_direct]
    | succ k ih =>
      have squared := pow_le_pow_direct
        (sub_nonneg_direct (interval (k + 1)).valid) (half k) 2
      rw [Rat.Bounds.Half.square_half] at squared
      apply squared.trans
      rw [quarterRadius_eq_mul_pow] at ih
      rw [quarterRadius_eq_mul_pow, pow_succ (1 / 4 : Fraction.Rational) k, ← Fraction.Field.mul_assoc]
      exact mul_le_mul_of_nonneg_right_direct ih (by decide)

private theorem refines_add (t : RealBracket) (i : Nat) :
    ∀ d : Nat, (t.interval (i + d)).Refines (t.interval i)
  | 0 => ⟨le_rfl, le_rfl⟩
  | d + 1 => Interval.Refinement.intervalRefines_trans (t.nested (i + d)) (refines_add t i d)

/-- Every later interval refines the interval at the supplied earlier stage. -/
theorem refines (t : RealBracket) {i j : Nat} (order : i ≤ j) :
    (t.interval j).Refines (t.interval i) := by
  exact Nat.add_sub_of_le order ▸ refines_add t i (j - i)

/-- The sample from a later interval is inside the earlier interval. -/
theorem sample_inside (t : RealBracket) {i j : Nat} (order : i ≤ j) :
    (t.interval i).Contains (t.interval j).lower :=
  let bounds := t.refines order
  ⟨bounds.1, (t.interval j).valid.trans bounds.2⟩

/-- The squared distance between two ordered samples is paid by the earlier stage. -/
theorem sample_sub_sq (t : RealBracket) {i j : Nat} (order : i ≤ j) :
    ((t.interval j).lower - (t.interval i).lower) ^ 2 ≤ quarterRadius (t.initial.width ^ 2) i :=
  (Interval.parameter_sub_sq_le_width_sq (t.interval i)
    (t.sample_inside order) (t.sample_inside (Nat.le_refl i))).trans (t.contracts i)

/-- Scaling squared widths by a nonnegative sensitivity scales their geometric allowance. -/
theorem scaled_width_sq (t : RealBracket) {factor : Fraction.Rational} (nonnegative : 0 ≤ factor) (k : Nat) :
    factor * (t.interval k).width ^ 2 ≤ quarterRadius (factor * t.initial.width ^ 2) k := by
  apply (mul_le_mul_of_nonneg_left_direct (t.contracts k) nonnegative).trans
  rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, Fraction.Field.mul_assoc]

/-- Select a stage where the squared bracket width pays a nonnegative Lipschitz factor.

The positive tolerance is already in squared units. No square root of it or of the factor is needed. -/
def stageForSquaredWidth (t : RealBracket) (factor : Fraction.Rational) (nonnegative : 0 ≤ factor)
    (start : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    {k : Nat // start ≤ k ∧ factor * (t.interval k).width ^ 2 < target} :=
  let scale := factor * t.initial.width ^ 2
  let k := Search.firstQuarterBelow scale start target
  ⟨k, Search.firstQuarterBelow_ge ..,
    (t.scaled_width_sq nonnegative k).trans_lt (Search.firstQuarterBelow_accurate
      scale (mul_nonneg_direct nonnegative (sq_nonneg_direct _)) start target positive)⟩

/-- First geometric stage paying the requested tolerance for the scaled width. -/
@[expose] def widthStage (t : RealBracket) (factor : Fraction.Rational) (start : Nat)
    (epsilon : Fraction.Rational) : Nat :=
  Search.firstQuarterBelow (factor ^ 2 * t.initial.width ^ 2) start (epsilon ^ 2)

/-- The scaled-width request respects the supplied starting stage. -/
theorem widthStage_ge (t : RealBracket) (factor : Fraction.Rational) (start : Nat) (epsilon : Fraction.Rational) :
    start ≤ t.widthStage factor start epsilon :=
  Search.firstQuarterBelow_ge _ _ _

/-- Every subsequent actual width strictly meets the same scaled tolerance, for either sign of the scale. -/
theorem widthStage_accurate_strict (t : RealBracket) (factor : Fraction.Rational) {start j : Nat}
    {epsilon : Fraction.Rational} (positive : 0 < epsilon) (later : t.widthStage factor start epsilon ≤ j) :
    -epsilon < factor * (t.interval j).width ∧ factor * (t.interval j).width < epsilon := by
  have nonnegative := mul_nonneg_direct (sq_nonneg_direct factor) (sq_nonneg_direct t.initial.width)
  have paid := Search.firstQuarterBelow_accurate _ nonnegative start
    (epsilon ^ 2) (pow_pos_direct positive 2)
  have strictSq : (factor * (t.interval j).width) ^ 2 < epsilon ^ 2 := by
    rw [Fraction.Field.mul_pow_direct]
    exact (t.scaled_width_sq (sq_nonneg_direct factor) j).trans_lt
      ((quarterRadius_antitone nonnegative later).trans_lt paid)
  have bounds := Rat.Bounds.Square.signed_bounds_of_sq_le_sq positive.le strictSq.le
  constructor
  · apply lt_of_le_of_ne bounds.1
    intro eq
    have sqEq : (factor * (t.interval j).width) ^ 2 = epsilon ^ 2 := by rw [← eq]; ring1
    exact strictSq.ne sqEq
  · apply lt_of_le_of_ne bounds.2
    intro eq
    exact strictSq.ne (congrArg (· ^ 2) eq)

/-- Every subsequent actual width meets the same scaled tolerance, for either sign of the scale. -/
theorem widthStage_accurate (t : RealBracket) (factor : Fraction.Rational) {start j : Nat}
    {epsilon : Fraction.Rational} (positive : 0 < epsilon) (later : t.widthStage factor start epsilon ≤ j) :
    factor * (t.interval j).width ≤ epsilon :=
  (t.widthStage_accurate_strict factor positive later).2.le

/-- A squared Lipschitz estimate and endpoint residual bound give geometric vanishing at stage `k`.

At stage `k` the lower endpoint's residual must fit inside the difference of the two endpoint values.
This includes exact singleton hits. -/
theorem eval_sq_le (t : RealBracket) (f : Fraction.Rational → Fraction.Rational)
    {factor : Fraction.Rational} (nonnegative : 0 ≤ factor)
    (lipschitz : ∀ {x y}, t.initial.Contains x → t.initial.Contains y →
      (f x - f y) ^ 2 ≤ factor * (x - y) ^ 2)
    (k : Nat)
    (residual : (f (t.interval k).lower) ^ 2 ≤
      (f (t.interval k).upper - f (t.interval k).lower) ^ 2) :
    (f (t.interval k).lower) ^ 2 ≤ quarterRadius (factor * t.initial.width ^ 2) k := by
  have ref := Interval.Refinement.intervalRefines_trans (t.refines (Nat.zero_le k)) t.startsInside
  have lo := ref.1
  have hi := ref.2
  have delta := lipschitz (x := (t.interval k).upper) (y := (t.interval k).lower)
    ⟨lo.trans (t.interval k).valid, hi⟩ ⟨lo, (t.interval k).valid.trans hi⟩
  exact residual.trans (delta.trans (t.scaled_width_sq nonnegative k))

/-- Opposite weak endpoint signs bound the residual of every rational reading in this stage.
The squared Lipschitz factor is taken on the original interval, and the stage pays its geometric width. -/
theorem residual_sq_le (t : RealBracket) (f : Fraction.Rational → Fraction.Rational)
    {factor : Fraction.Rational} (nonnegative : 0 ≤ factor)
    (lip : ∀ {x y}, t.initial.Contains x → t.initial.Contains y → (f x - f y) ^ 2 ≤ factor * (x - y) ^ 2)
    (k : Nat) {x : Fraction.Rational} (inside : (t.interval k).Contains x)
    (signs : (f (t.interval k).lower ≤ 0 ∧ 0 ≤ f (t.interval k).upper) ∨
      (f (t.interval k).upper ≤ 0 ∧ 0 ≤ f (t.interval k).lower)) :
    (f x) ^ 2 ≤ quarterRadius (factor * t.initial.width ^ 2) k := by
  have nested := Interval.Refinement.intervalRefines_trans (t.refines (Nat.zero_le k)) t.startsInside
  have contains {p : Fraction.Rational} (member : (t.interval k).Contains p) : t.initial.Contains p :=
    ⟨nested.1.trans member.1, member.2.trans nested.2⟩
  exact (Interval.residual_sq_le_of_endpoint_signs (t.interval k) f inside nonnegative
    (fun member => lip (contains member) (contains inside)) signs).trans (t.scaled_width_sq nonnegative k)

/-- Sampling lower endpoints embeds the bracket calculation in the real Gaussian axis. -/
@[expose] def source (t : RealBracket) : Geometric.GeometricApproximation where
  sample k := RationalEmbedding.realPoint (t.interval k).lower
  errorScale := t.initial.width ^ 2
  errorScale_nonneg := sq_nonneg_direct _
  later_close := by
    intro i j order
    rw [RationalEmbedding.realPoint_sub, RationalEmbedding.normSq_realPoint]
    exact t.sample_sub_sq order
  centerBound := t.initial.squareBound
  centerBound_nonneg := t.initial.squareBound_nonneg
  sample_bounded := by
    intro k
    rw [RationalEmbedding.normSq_realPoint]
    have inside := t.sample_inside (Nat.zero_le k)
    exact Interval.Bounds.sq_le_squareBound ⟨t.startsInside.1.trans inside.1, inside.2.trans t.startsInside.2⟩

/-- The coherent channel of this bracket's original sample process. -/
@[expose] def channel (t : RealBracket) : CoherentNamed :=
  CoherentNamed.ofApproximation t.source.toApproximation

/-- Once both endpoints agree, all later samples represent that exact rational point. -/
def exactAt (t : RealBracket) (k : Nat) (hit : (t.interval k).lower = (t.interval k).upper) :
    Equivalence.NamedEquivalent t.channel.name
      (Coherence.exact (RationalEmbedding.realPoint (t.interval k).lower)).name := by
  let point := RationalEmbedding.realPoint (t.interval k).lower
  have same : Equivalence.Equivalent t.source.toApproximation (Sequence.Constant.constantApproximation point) := by
    refine ⟨fun i j target positive => ⟨max i k, j, Data.Nat.Order.le_max_left _ _, Nat.le_refl _, ?_⟩⟩
    intro m n later _
    have inside := t.sample_inside ((Data.Nat.Order.le_max_right i k).trans later)
    have upper := inside.2
    rw [← hit] at upper
    have fixed := le_antisymm upper inside.1
    change Norm.Basic.normSq (RationalEmbedding.realPoint (t.interval m).lower - point) < target
    rw [fixed, show RationalEmbedding.realPoint (t.interval k).lower - point = 0 from Basic.sub_self point,
      Norm.Basic.normSq_zero]
    exact positive
  exact same.toNamed.trans (Sequence.Name.Exact.exact_toConstantNamed point).symm

/-- Every possible reading from stage `k` is real and lies in that stage's interval. -/
theorem contains (t : RealBracket) (k : Nat) :
    Approximation.Gaussian.Name.RealInterval.Contains (t.interval k) ⟨t.channel.name.process, k⟩ := by
  intro value possible
  change ∃ j : Nat, k ≤ j ∧ value = RationalEmbedding.realPoint (t.interval j).lower at possible
  obtain ⟨j, order, rfl⟩ := possible
  exact ⟨rfl, t.sample_inside order⟩

/-- Both rational endpoints bound the bracket channel in approximate real order at every stage. -/
def inBracket (t : RealBracket) (k : Nat) :
    ApproxLe (Coherence.exact (RationalEmbedding.realPoint (t.interval k).lower)) t.channel ×
      ApproxLe t.channel (Coherence.exact (RationalEmbedding.realPoint (t.interval k).upper)) := by
  apply ApproxLe.ofSampleBounds t.source _ _ (fun _ _ => k)
  intro eps positive m hm
  have inside := t.sample_inside hm
  constructor
  · exact (add_zero _).symm.trans_le (add_le_add_direct inside.1 positive.le)
  · exact (add_zero _).symm.trans_le (add_le_add_direct inside.2 positive.le)

/-- A strict gap below any stage's lower endpoint separates the channel from the same lower input. -/
def strictLowerAt (t : RealBracket) (k : Nat) {u : CoherentNamed}
    (h : Strict u (Coherence.exact (RationalEmbedding.realPoint (t.interval k).lower))) : Strict u t.channel where
  firstState := h.firstState
  firstPersists := h.firstPersists
  secondState := k
  secondPersists := fun ⟨j, order, eq⟩ => ⟨j, Nat.zero_le j, eq⟩
  gap := h.gap
  positive := h.positive
  lower := by
    intro x y hx hy
    have gap := h.lower hx (by change _ = _; rfl)
    exact gap.trans (sub_le_sub_right_direct (t.contains k hy).2.1 x.re)

/-- A strict gap below the initial lower endpoint separates the channel from the same lower input. -/
def strictLower (t : RealBracket) {u : CoherentNamed}
    (h : Strict u (Coherence.exact (RationalEmbedding.realPoint t.initial.lower))) : Strict u t.channel where
  firstState := h.firstState
  firstPersists := h.firstPersists
  secondState := (0 : Nat)
  secondPersists := fun possible => possible
  gap := h.gap
  positive := h.positive
  lower := by
    intro x y hx hy
    have gap := h.lower hx (by change _ = _; rfl)
    have bound := t.startsInside.1.trans ((t.contains 0 hy).2.1)
    exact gap.trans (sub_le_sub_right_direct bound x.re)

/-- A strict gap above any stage's upper endpoint separates the channel from the same upper input. -/
def strictUpperAt (t : RealBracket) (k : Nat) {v : CoherentNamed}
    (h : Strict (Coherence.exact (RationalEmbedding.realPoint (t.interval k).upper)) v) : Strict t.channel v where
  firstState := k
  firstPersists := fun ⟨j, order, eq⟩ => ⟨j, Nat.zero_le j, eq⟩
  secondState := h.secondState
  secondPersists := h.secondPersists
  gap := h.gap
  positive := h.positive
  lower := by
    intro x y hx hy
    have gap := h.lower (by change _ = _; rfl) hy
    exact gap.trans (sub_le_sub_left_direct (t.contains k hx).2.2 y.re)

/-- A strict gap above the initial upper endpoint separates the channel from the same upper input. -/
def strictUpper (t : RealBracket) {v : CoherentNamed}
    (h : Strict (Coherence.exact (RationalEmbedding.realPoint t.initial.upper)) v) : Strict t.channel v where
  firstState := (0 : Nat)
  firstPersists := fun possible => possible
  secondState := h.secondState
  secondPersists := h.secondPersists
  gap := h.gap
  positive := h.positive
  lower := by
    intro x y hx hy
    have gap := h.lower (by change _ = _; rfl) hy
    have bound := ((t.contains 0 hx).2.2).trans t.startsInside.2
    exact gap.trans (sub_le_sub_left_direct bound y.re)

/-- The same real samples witness agreement with the conjugate channel. -/
def isReal (t : RealBracket) : Equivalence.NamedEquivalent t.channel.name t.channel.conj.name :=
  (CoherentNamed.conj_geometricWith t.source t.source (Equivalence.NamedEquivalent.refl _) (fun _ => by
    apply Data.Gaussian.Basic.ext
    · rfl
    · change (0 : Fraction.Rational) = -0
      rw [neg_zero])).symm

/-- A computed result together with the actual contracting bracket of its reported root. -/
structure Realization (α : Type u) (root : α → CoherentNamed) where
  /-- The original result, including its certificates. -/
  result : α
  /-- The retained interval computation used to construct its root. -/
  bracket : RealBracket
  /-- The result reports this bracket's own channel. -/
  root_eq : root result = bracket.channel

constructive_injectivity Realization

end RealBracket
end Purelib.Data.CCL.Name
end
