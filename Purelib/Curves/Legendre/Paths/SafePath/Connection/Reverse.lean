module

public import Purelib.Curves.Legendre.Paths.AxisSegment.Connection.Reverse
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.NatCast
import Purelib.LinearAlgebra.Gaussian.Norm.Successive
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
import Purelib.Algebra.Recurrence.Affine.Constant

/-! # Connection reversal on a finite safe Legendre path

Each original axis and its reverse share a fine count. A single forward
pass initializes the axes in path order. The reverse pass begins at the
actual terminal value and keeps the opposite order, including stationary
axes. The empty path returns its initial vector exactly.
-/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin_congr sumFin_zero)
open Purelib.Algebra.Recurrence
open Purelib.Calculus.Linear
open Purelib.Curves.Legendre.Paths.AxisSegment
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (zipWith)
open Purelib.Data.Vector.Basic (zipWith_apply)
open Purelib.LinearAlgebra.Gaussian

set_option genInjectivity false in
/-- One cons-step of a count-matched round-trip connection trace, parameterized by the inner return trace family. -/
structure ConnectionReturnStep {start middle : Canonical} {segment : AxisSegment start middle}
    (safe : AxisSegment.Safe segment) (refinement : Nat)
    (Inner : Vec Canonical 2 → Vec Canonical 2 → Type)
    (initial returned : Vec Canonical 2) : Type where
  /-- The forward axis connection preparation on the shared fine grid. -/
  forward : safe.ConnectionPreparation
    (Euler.intervalCount 2 safe.reverse.connectionCoefficientCeiling
      safe.reverse.connectionCoefficientCeiling_nonnegative * refinement) initial
  /-- The intermediate vector returned by the inner path before the reverse head executes. -/
  innerReturn : Vec Canonical 2
  /-- The retained inner round-trip trace starting from the forward endpoint. -/
  inner : Inner forward.value innerReturn
  /-- The reverse axis connection preparation on the shared fine grid. -/
  backward : safe.reverse.ConnectionPreparation
    (Euler.intervalCount 2 safe.connectionCoefficientCeiling
      safe.connectionCoefficientCeiling_nonnegative * refinement) innerReturn
  /-- The reverse axis endpoint equals the retained returned vector. -/
  backward_value : backward.value = returned

/-- The actual paired axis caches between the given initial and returned vectors.

The inner path starts at the retained forward endpoint. Its actual
return initializes the original axis in the opposite direction, on that
axis's shared grid. The terminal equality exposes the literal endpoint.
-/
@[expose] def ConnectionReturnTrace (refinement : Nat) :
    {start finish : Canonical} → SafePath start finish → Vec Canonical 2 → Vec Canonical 2 → Type
  | _, _, .nil _, initial, returned => PLift (returned = initial)
  | _, _, .cons _ safe remaining, initial, returned =>
      ConnectionReturnStep safe refinement (remaining.ConnectionReturnTrace refinement) initial returned

/-- Retain the literal return and the original axis endpoint caches in both orientations. -/
@[expose] def ConnectionReturn {start finish : Canonical} (path : SafePath start finish)
    (refinement : Nat) (initial : Vec Canonical 2) : Type :=
  (returned : Vec Canonical 2) × path.ConnectionReturnTrace refinement initial returned

/-- Execute each orientation of each original axis exactly once, reusing its retained count.

The next forward axis starts from the given head's computed endpoint. Once
the inner path has returned, the reverse head consumes that same backward
endpoint and its earlier selected count.
-/
def prepareConnectionReturn (refinement : Nat) (positive : 0 < refinement) :
    {start finish : Canonical} → (path : SafePath start finish) →
    (initial : Vec Canonical 2) → path.ConnectionReturn refinement initial
  | _, _, .nil _, initial => ⟨initial, ⟨rfl⟩⟩
  | _, _, .cons _ safe remaining, initial =>
      let reversed := safe.reverse
      let forwardCoarse := Euler.intervalCount 2 safe.connectionCoefficientCeiling
        safe.connectionCoefficientCeiling_nonnegative
      let reverseCoarse := Euler.intervalCount 2 reversed.connectionCoefficientCeiling
        reversed.connectionCoefficientCeiling_nonnegative
      let forward := safe.prepareConnectionFromCoarse ⟨forwardCoarse, rfl⟩ (reverseCoarse * refinement)
        (Nat.mul_pos (Euler.intervalCount_positive 2 _ _) positive) initial
      let inner := prepareConnectionReturn refinement positive remaining forward.value
      let backward := reversed.prepareConnectionFromCoarse ⟨reverseCoarse, rfl⟩ (forwardCoarse * refinement)
        (Nat.mul_pos (Euler.intervalCount_positive 2 _ _) positive) inner.1
      ⟨backward.value, ⟨forward, inner.1, inner.2, backward, rfl⟩⟩

/-- Read the original axis coarse selector for one oriented path segment. -/
private def axisCoarse {start finish : Canonical} {segment : AxisSegment start finish}
    (safe : AxisSegment.Safe segment) : Nat :=
  Euler.intervalCount 2 safe.connectionCoefficientCeiling safe.connectionCoefficientCeiling_nonnegative

/-- Bound the initial-value response at a retained coarse count. -/
private def amplify (coarse : Nat) : Rational :=
  Affine.iterate (fun _ => 2) (fun _ => 0) 1 coarse

/-- Bound the response to an initial difference on an axis by its own whole-axis grid. -/
private def axisAmplification {start finish : Canonical} {segment : AxisSegment start finish}
    (safe : AxisSegment.Safe segment) : Rational :=
  amplify (axisCoarse safe)

/-- Bound the common-grid reverse local defects using a ceiling on the initial squared norm. -/
private def axisReversalFactor {start finish : Canonical} {segment : AxisSegment start finish}
    (safe : AxisSegment.Safe segment) (initialBound : Rational) : Rational :=
  safe.connectionReverseDefectFactor * (axisAmplification safe * initialBound)

/-- A path-only bound on the round-trip error at unit refinement, scaled by an initial norm ceiling.

The factor is independent of the fine refinement. The inner path uses
the forward axis's amplification. The reverse axis applies its own
amplification to that inner return error and adds its local reversal
contribution, on the common forward/backward grid.
-/
def connectionReturnScale : {start finish : Canonical} → SafePath start finish → Rational → Rational
  | _, _, .nil _, _ => 0
  | _, _, .cons _ safe remaining, initialBound =>
      let forwardCoarse := axisCoarse safe
      let reverseCoarse := axisCoarse safe.reverse
      let forwardBound := amplify forwardCoarse * initialBound
      2 * (Euler.endpointScale reverseCoarse (safe.connectionReverseDefectFactor * forwardBound) /
        (forwardCoarse : Rational) +
        amplify reverseCoarse * connectionReturnScale remaining forwardBound)

/-- The actual ordered reversal scale is nonnegative for an initial quadrance ceiling. -/
theorem connectionReturnScale_nonnegative {start finish : Canonical} (path : SafePath start finish)
    {bound : Rational} (nonnegative : 0 ≤ bound) : 0 ≤ path.connectionReturnScale bound := by
  have growth (count : Nat) : 0 ≤ amplify count :=
    Affine.iterate_nonnegative _ _ _ _ (by decide +kernel)
      (fun _ _ => by decide +kernel) (fun _ _ => by decide +kernel)
  induction path generalizing bound with
  | nil _ => exact Order.Basic.le_refl _
  | cons _ safe remaining prior =>
    let forwardBound := amplify (axisCoarse safe) * bound
    have forwardNonnegative : 0 ≤ forwardBound := mul_nonneg_direct (growth _) nonnegative
    have endpointNonnegative := Euler.endpointScale_nonnegative (axisCoarse safe.reverse) _
      (mul_nonneg_direct safe.connectionReverseDefectFactor_nonnegative forwardNonnegative)
    have paid := add_le_add_direct
      (Order.Field.div_nonneg_direct endpointNonnegative (Cast.Order.natCast_le_direct (Nat.zero_le (axisCoarse safe))))
      (mul_nonneg_direct (growth (axisCoarse safe.reverse)) (prior forwardNonnegative))
    rw [show (0 : Rational) + 0 = 0 by decide +kernel] at paid
    exact mul_nonneg_direct (by decide +kernel) paid

namespace ConnectionReturnTrace

/-- Read the actual turn from the innermost initial vector after every forward axis. -/
@[expose] def forwardValue {refinement : Nat} :
    {start finish : Canonical} → {path : SafePath start finish} → {initial returned : Vec Canonical 2} →
    path.ConnectionReturnTrace refinement initial returned → Vec Canonical 2
  | _, _, .nil _, initial, _, _ => initial
  | _, _, .cons _ _ remaining, _, _, prepared => forwardValue (path := remaining) prepared.inner

/-- The original empty round trip retains its initial vector. -/
theorem nil_value {point : Canonical} {refinement : Nat} {initial returned : Vec Canonical 2}
    (prepared : (SafePath.nil point).ConnectionReturnTrace refinement initial returned) :
    returned = initial := prepared.down

/-- The two actual head-axis preparations retain the same fine grid. -/
theorem cons_count_eq {start middle finish : Canonical} {segment : AxisSegment start middle}
    {safe : AxisSegment.Safe segment} {remaining : SafePath middle finish} {refinement : Nat}
    {initial returned : Vec Canonical 2}
    (prepared : (SafePath.cons segment safe remaining).ConnectionReturnTrace refinement initial returned) :
    prepared.backward.count = prepared.forward.count :=
  prepared.backward.count_eq.trans ((Nat.mul_left_comm _ _ _).trans prepared.forward.count_eq.symm)

/-- The returned endpoint has a uniform whole-path reversal error on the executed paired grids.

The original squared-norm ceiling determines a scale independent of the
fine refinement. The proof pays the inner path's actual return before
charging the reverse head with initial-value stability and its local
reversal error.
-/
theorem difference_le {start finish : Canonical} {path : SafePath start finish} {refinement : Nat}
    (positive : 0 < refinement) {initial returned : Vec Canonical 2}
    (prepared : path.ConnectionReturnTrace refinement initial returned)
    (initialBound : Rational) (initialNorm : Norm.vector initial ≤ initialBound) :
    Norm.vector (zipWith (fun first last => first - last) initial returned) ≤
      path.connectionReturnScale initialBound / (refinement : Rational) := by
  induction path generalizing initial returned initialBound with
  | nil _ =>
    rw [nil_value prepared]
    change Norm.vector (zipWith (fun first last => first - last) initial initial) ≤ 0 / (refinement : Rational)
    rw [Field.zero_div_direct]
    unfold Norm.vector
    exact (sumFin_congr (fun row =>
      (congrArg _ ((zipWith_apply _ _ _ row).trans (Data.Gaussian.Basic.sub_self _))).trans
        Data.Gaussian.Norm.Basic.normSq_zero)).trans sumFin_zero |>.le
  | cons segment safe remaining prior =>
    let forward := prepared.forward
    let backward := prepared.backward
    let forwardPositive := Nat.mul_pos
      (Euler.intervalCount_positive 2 safe.reverse.connectionCoefficientCeiling
        safe.reverse.connectionCoefficientCeiling_nonnegative) positive
    let backwardPositive := Nat.mul_pos
      (Euler.intervalCount_positive 2 safe.connectionCoefficientCeiling
        safe.connectionCoefficientCeiling_nonnegative) positive
    let comparison := safe.reverse.prepareConnection (axisCoarse safe * refinement)
      backwardPositive forward.value
    have forwardAmplification : forward.amplification = axisAmplification safe :=
      congrArg amplify forward.coarse_eq
    have comparisonAmplification : comparison.amplification = axisAmplification safe.reverse :=
      congrArg amplify comparison.coarse_eq
    have aligned : comparison.count = forward.count :=
      (comparison.count_eq.trans backward.count_eq.symm).trans prepared.cons_count_eq
    have forwardNorm : Norm.vector forward.value ≤ axisAmplification safe * initialBound := by
      have growing := forward.prefix_norm_le forwardPositive forward.count (Nat.le_refl _)
      rw [← forward.value_eq] at growing
      exact growing.trans ((mul_le_mul_of_nonneg_left_direct initialNorm forward.amplification_nonnegative).trans_eq
        (congrArg (fun amplification : Rational => amplification * initialBound) forwardAmplification))
    have innerBound := prior prepared.inner _ forwardNorm
    have stability := comparison.difference_le_amplification backwardPositive backward
    have returnedEq : backward.value = returned := prepared.backward_value
    change Norm.vector (zipWith (fun first last => first - last) comparison.value backward.value) ≤
      comparison.amplification * Norm.vector (zipWith (fun first last => first - last)
        forward.value prepared.innerReturn) at stability
    rw [returnedEq, comparisonAmplification] at stability
    have outerBound := stability.trans (mul_le_mul_of_nonneg_left_direct innerBound
      (comparisonAmplification ▸ comparison.amplification_nonnegative))
    have localError := forward.reverse_value_le forwardPositive comparison backwardPositive aligned
    have localFactor : forward.reversalFactor ≤ axisReversalFactor safe initialBound := by
      unfold AxisSegment.Safe.ConnectionPreparation.reversalFactor axisReversalFactor
      rw [← forwardAmplification]
      exact mul_le_mul_of_nonneg_left_direct
        (mul_le_mul_of_nonneg_left_direct initialNorm forward.amplification_nonnegative)
        safe.connectionReverseDefectFactor_nonnegative
    have responseFactor : Euler.endpointScale comparison.coarse forward.reversalFactor ≤
        Euler.endpointScale (axisCoarse safe.reverse) (axisReversalFactor safe initialBound) := by
      unfold Euler.endpointScale
      have coarseEq : comparison.coarse = axisCoarse safe.reverse := comparison.coarse_eq
      rw [coarseEq]
      exact mul_le_mul_of_nonneg_left_direct localFactor
        (mul_nonneg_direct (by decide +kernel) (Euler.doublingResponse_nonnegative _))
    have localBound : Norm.vector (zipWith (fun first last => first - last) initial comparison.value) ≤
        Euler.endpointScale (axisCoarse safe.reverse) (axisReversalFactor safe initialBound) /
          ((axisCoarse safe * refinement : Nat) : Rational) := localError.trans (by
      rw [Field.div_eq_mul_inv_direct, Field.div_eq_mul_inv_direct]
      exact mul_le_mul_of_nonneg_right_direct responseFactor
        (Order.Field.inv_pos_direct (Cast.Order.natCast_pos_direct backwardPositive)).le)
    refine (Norm.vector_sub_le_via initial comparison.value returned).trans ?_
    refine (mul_le_mul_of_nonneg_left_direct (add_le_add_direct localBound outerBound)
      (by decide +kernel)).trans_eq ?_
    change _ = (2 * (Euler.endpointScale (axisCoarse safe.reverse) (axisReversalFactor safe initialBound) /
      (axisCoarse safe : Rational) +
      axisAmplification safe.reverse * connectionReturnScale remaining (axisAmplification safe * initialBound))) /
        (refinement : Rational)
    simp only [Field.div_eq_mul_inv_direct, Algebra.NatCast.mul, Field.inv_mul_direct]
    ring1

end ConnectionReturnTrace

namespace ConnectionReturn

variable {start finish : Canonical} {path : SafePath start finish} {refinement : Nat}
variable {initial : Vec Canonical 2} (prepared : path.ConnectionReturn refinement initial)

/-- Read the independently executed forward endpoint before the reverse path begins. -/
@[expose] def forwardValue : Vec Canonical 2 := prepared.2.forwardValue

/-- Read the endpoint of the actual reverse traversal. -/
@[expose] def value : Vec Canonical 2 := prepared.1

/-- Each original empty round trip returns the preserved initial vector. -/
theorem nil_value {point : Canonical}
    (prepared : (SafePath.nil point).ConnectionReturn refinement initial) :
    prepared.value = initial := prepared.2.nil_value

/-- The actual return differs from the given initial vector by a uniform inverse-refinement bound. -/
theorem difference_le (positive : 0 < refinement) :
    Norm.vector (zipWith (fun first last => first - last) initial prepared.value) ≤
      path.connectionReturnScale (Norm.vector initial) / (refinement : Rational) :=
  prepared.2.difference_le positive _ (Order.Basic.le_refl _)

end ConnectionReturn

end Purelib.Curves.Legendre.Paths.SafePath

end
