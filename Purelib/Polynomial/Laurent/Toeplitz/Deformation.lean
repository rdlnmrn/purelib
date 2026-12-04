module

public import Purelib.Polynomial.Laurent.Toeplitz
public import Purelib.Polynomial.Laurent.Circle.Deformation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Actual recurrence boundary ledgers along certified Laurent deformations

One original finite schedule certifies the displayed coefficient path.
Endpoints and rational queries retain their own original normalization,
inventory, independent winding and actual recurrence boundary normal form.
The index comparison allows collisions and changes of degree or pole order.
-/

public section

namespace Purelib.Polynomial.Laurent.Toeplitz.Deformation

open Purelib.Data.Rat.Fraction (Rational)
open Circle.Deformation (Uniform)
open Purelib.Polynomial.Laurent.Path (Parameter)

set_option genInjectivity false in
/-- One actual parameter's original circle result and its own recurrence boundary ledger. -/
structure Evaluation {path : Path} (uniform : Uniform path) (parameter : Rational)
    (inside : Parameter parameter) where
  /-- The same original parameter symbol's normalization, full margin, inventory and independent winding. -/
  circle : Circle.Deformation.Evaluation uniform parameter inside
  /-- The actual parameter recurrence ledger consumes the retained original circle computation. -/
  result : Toeplitz.Comparison circle.normalized circle.paths circle.clearance
  /-- The complete parameter ledger extends that same cached original circle result. -/
  result_eq : result = Toeplitz.Comparison.ofCircle circle.result circle.result_eq

constructive_injectivity Evaluation

namespace Evaluation

variable {path : Path} {uniform : Uniform path} {parameter : Rational} {inside : Parameter parameter}

/-- Retain checked original parameter-circle and actual recurrence caches without replaying either producer. -/
@[expose] def ofCaches (circle : Circle.Deformation.Evaluation uniform parameter inside)
    (result : Toeplitz.Comparison circle.normalized circle.paths circle.clearance)
    (resultEq : result = Toeplitz.Comparison.ofCircle circle.result circle.result_eq) :
    Evaluation uniform parameter inside :=
  { circle, result, result_eq := resultEq }

/-- Extend one already computed original parameter result with its own actual recurrence ledger. -/
@[expose] def ofCircle (circle : Circle.Deformation.Evaluation uniform parameter inside) :
    Evaluation uniform parameter inside :=
  let result := Toeplitz.Comparison.ofCircle circle.result circle.result_eq
  ofCaches circle result rfl

/-- Construct an actual parameter's original circle comparison and recurrence ledger once. -/
@[expose] def prepare (uniform : Uniform path) (parameter : Rational) (inside : Parameter parameter) :
    Evaluation uniform parameter inside :=
  let circle := Circle.Deformation.Evaluation.prepare uniform parameter inside
  ofCircle circle

/-- The actual parameter ledger retains exactly its original cached circle comparison. -/
theorem result_circle (evaluation : Evaluation uniform parameter inside) :
    evaluation.result.circle = evaluation.circle.result :=
  (congrArg (fun result : Toeplitz.Comparison evaluation.circle.normalized
    evaluation.circle.paths evaluation.circle.clearance => result.circle) evaluation.result_eq).trans rfl

/-- The actual parameter's recurrence defect is the negative of its own independent original winding. -/
theorem index_eq_neg_winding (evaluation : Evaluation uniform parameter inside) :
    evaluation.result.index = -evaluation.circle.result.reading.winding :=
  evaluation.result.index_eq_neg_winding.trans
    (congrArg (fun circle => -circle.reading.winding) evaluation.result_circle)

/-- Checked complete parameter caches recover the same actual recurrence extension of the original circle result. -/
theorem ofCaches_eq_ofCircle (circle : Circle.Deformation.Evaluation uniform parameter inside)
    (result : Toeplitz.Comparison circle.normalized circle.paths circle.clearance)
    (resultEq : result = Toeplitz.Comparison.ofCircle circle.result circle.result_eq) :
    ofCaches circle result resultEq = ofCircle circle := by
  cases resultEq
  rfl

/-- Restore the same retained parameter construction without rebuilding its original circle result. -/
theorem restore (evaluation : Evaluation uniform parameter inside) : evaluation = ofCircle evaluation.circle := by
  cases evaluation with
  | mk circle result resultEq => exact ofCaches_eq_ofCircle circle result resultEq

end Evaluation

set_option genInjectivity false in
/-- The original sufficient deformation schedule and the two actual endpoint recurrence ledgers. -/
structure Comparison {path : Path} (uniform : Uniform path) where
  /-- The once-constructed original schedule and complete independent endpoint circle comparisons. -/
  circle : Circle.Deformation.Comparison uniform
  /-- The original comparison is the automatic sufficient constructor on this same certified path. -/
  circle_eq : circle = Circle.Deformation.Comparison.prepare uniform
  /-- The actual initial recurrence ledger extends the original cached initial circle result. -/
  initial : Evaluation uniform 0 ⟨by decide, by decide⟩
  /-- The complete initial extension reuses that same retained original initial result. -/
  initial_eq : initial = Evaluation.ofCircle circle.initial
  /-- The actual terminal recurrence ledger extends the original cached terminal circle result. -/
  terminal : Evaluation uniform 1 ⟨by decide, by decide⟩
  /-- The complete terminal extension reuses that same retained original terminal result. -/
  terminal_eq : terminal = Evaluation.ofCircle circle.terminal

constructive_injectivity Comparison

namespace Comparison

variable {path : Path} {uniform : Uniform path}

/-- Retain checked original deformation and actual endpoint caches without replaying their producers. -/
@[expose] def ofCaches (circle : Circle.Deformation.Comparison uniform)
    (circleEq : circle = Circle.Deformation.Comparison.prepare uniform)
    (initial : Evaluation uniform 0 ⟨by decide, by decide⟩)
    (initialEq : initial = Evaluation.ofCircle circle.initial)
    (terminal : Evaluation uniform 1 ⟨by decide, by decide⟩)
    (terminalEq : terminal = Evaluation.ofCircle circle.terminal) : Comparison uniform :=
  { circle, circle_eq := circleEq, initial, initial_eq := initialEq, terminal, terminal_eq := terminalEq }

/-- Construct one original deformation schedule and extend its cached endpoints with actual recurrence ledgers. -/
@[expose] def prepare (uniform : Uniform path) : Comparison uniform :=
  let circle := Circle.Deformation.Comparison.prepare uniform
  let initial := Evaluation.ofCircle circle.initial
  let terminal := Evaluation.ofCircle circle.terminal
  ofCaches circle rfl initial rfl terminal rfl

/-- Query one actual parameter ledger without rebuilding the cached schedule or either endpoint. -/
@[expose] def evaluate (comparison : Comparison uniform) (parameter : Rational) (inside : Parameter parameter) :
    Evaluation uniform parameter inside :=
  let circle := comparison.circle.evaluate parameter inside
  Evaluation.ofCircle circle

/-- The initial recurrence extension retains exactly the original initial parameter construction. -/
theorem initial_circle (comparison : Comparison uniform) : comparison.initial.circle = comparison.circle.initial :=
  (congrArg (fun evaluation : Evaluation uniform 0 ⟨by decide, by decide⟩ => evaluation.circle)
    comparison.initial_eq).trans rfl

/-- The terminal recurrence extension retains exactly the original terminal parameter construction. -/
theorem terminal_circle (comparison : Comparison uniform) : comparison.terminal.circle = comparison.circle.terminal :=
  (congrArg (fun evaluation : Evaluation uniform 1 ⟨by decide, by decide⟩ => evaluation.circle)
    comparison.terminal_eq).trans rfl

/-- The actual endpoint recurrence boundary defects agree through collisions and support changes. -/
theorem index_eq (comparison : Comparison uniform) :
    comparison.terminal.result.index = comparison.initial.result.index := by
  rewrite [comparison.terminal.index_eq_neg_winding, comparison.initial.index_eq_neg_winding,
    comparison.terminal_circle, comparison.initial_circle, comparison.circle.winding_eq]
  rfl

/-- Every actual parameter's recurrence boundary defect agrees with the same cached initial endpoint. -/
theorem evaluation_index_eq (comparison : Comparison uniform)
    {parameter : Rational} {inside : Parameter parameter} (evaluation : Evaluation uniform parameter inside) :
    evaluation.result.index = comparison.initial.result.index := by
  rewrite [evaluation.index_eq_neg_winding, comparison.initial.index_eq_neg_winding,
    comparison.initial_circle, comparison.circle.evaluation_winding_eq evaluation.circle]
  rfl

/-- Checked complete deformation caches recover the same automatic recurrence comparison. -/
theorem ofCaches_eq_prepare (circle : Circle.Deformation.Comparison uniform)
    (circleEq : circle = Circle.Deformation.Comparison.prepare uniform)
    (initial : Evaluation uniform 0 ⟨by decide, by decide⟩)
    (initialEq : initial = Evaluation.ofCircle circle.initial)
    (terminal : Evaluation uniform 1 ⟨by decide, by decide⟩)
    (terminalEq : terminal = Evaluation.ofCircle circle.terminal) :
    ofCaches circle circleEq initial initialEq terminal terminalEq = prepare uniform := by
  cases circleEq
  cases initialEq
  cases terminalEq
  rfl

/-- The complete retained deformation comparison restores its same automatic construction. -/
theorem restore (comparison : Comparison uniform) : comparison = prepare uniform := by
  cases comparison with
  | mk circle circleEq initial initialEq terminal terminalEq =>
      exact ofCaches_eq_prepare circle circleEq initial initialEq terminal terminalEq

end Comparison

section ArbitraryInterval

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Laurent.Path (IntervalParameter)

set_option genInjectivity false in
/-- A common positive original-symbol margin across every rational parameter in an arbitrary closed interval
`[left, right]` and every rational unit-circle point. -/
structure UniformOn (path : Path) (left right : Rational) where
  /-- The interval endpoints are ordered. -/
  ordered : left ≤ right
  /-- The shared positive quadrance lower bound on the unit circle. -/
  bound : Rational
  /-- The shared boundary clearance is strictly positive. -/
  positive : 0 < bound
  /-- Every rational parameter in `[left, right]` satisfies the uniform unit-circle clearance. -/
  lower : ∀ parameter, IntervalParameter left right parameter → ∀ point : Canonical, point.normSq = 1 →
    bound ≤ Data.Gaussian.Norm.Basic.normSq ((path.symbol parameter).eval point)

constructive_injectivity UniformOn

namespace UniformOn

/-- Affine transport of a uniform clearance on `[left, right]` onto the reparameterized unit-cell path. -/
@[expose] def toUniform {path : Path} {left right : Rational} (uniform : UniformOn path left right) :
    Uniform (path.reparameterize left right) where
  bound := uniform.bound
  positive := uniform.positive
  lower := by
    intro u hU point hUnit
    have hSpanNonneg : 0 ≤ right - left := Arithmetic.sub_nonneg_direct uniform.ordered
    have hProdNonneg : 0 ≤ u * (right - left) := Arithmetic.mul_nonneg_direct hU.1 hSpanNonneg
    have hProdLe : u * (right - left) ≤ right - left := by
      have hM := Arithmetic.mul_le_mul_of_nonneg_right_direct hU.2 hSpanNonneg
      have hOne : (1 : Rational) * (right - left) = right - left := by ring1
      rw [hOne] at hM
      exact hM
    have hLeftLe : left ≤ left + u * (right - left) := by
      have h := Arithmetic.add_le_add_direct (Basic.le_refl left) hProdNonneg
      have hZ : left + 0 = left := by ring1
      rw [hZ] at h
      exact h
    have hLeRight : left + u * (right - left) ≤ right := by
      have h := Arithmetic.add_le_add_direct (Basic.le_refl left) hProdLe
      have hR : left + (right - left) = right := by ring1
      rw [hR] at h
      exact h
    rw [path.reparameterize_symbol]
    exact uniform.lower (left + u * (right - left)) ⟨hLeftLe, hLeRight⟩ point hUnit

end UniformOn

/-- Deformation comparison across an arbitrary closed rational interval `[left, right]`. -/
abbrev IntervalComparison {path : Path} {left right : Rational} (uniform : UniformOn path left right) :=
  Comparison uniform.toUniform

namespace IntervalComparison

variable {path : Path} {left right : Rational} {uniform : UniformOn path left right}

/-- Construct the Toeplitz deformation comparison on `[left, right]` via affine reparameterization. -/
@[expose] def prepare (uniform : UniformOn path left right) : IntervalComparison uniform :=
  Comparison.prepare uniform.toUniform

/-- The initial endpoint of the interval comparison evaluates the original path at `left`. -/
theorem initial_symbol_eq : (path.reparameterize left right).symbol 0 = path.symbol left :=
  path.reparameterize_symbol_zero left right

/-- The terminal endpoint of the interval comparison evaluates the original path at `right`. -/
theorem terminal_symbol_eq : (path.reparameterize left right).symbol 1 = path.symbol right :=
  path.reparameterize_symbol_one left right

/-- Endpoint Toeplitz Fredholm indices agree across any uniformly clear closed rational interval `[left, right]`. -/
theorem index_eq (comparison : IntervalComparison uniform) :
    comparison.terminal.result.index = comparison.initial.result.index :=
  Comparison.index_eq comparison

end IntervalComparison

end ArbitraryInterval

end Purelib.Polynomial.Laurent.Toeplitz.Deformation

end
