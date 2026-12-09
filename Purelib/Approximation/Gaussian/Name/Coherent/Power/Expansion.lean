module

public import Purelib.Approximation.Gaussian.Name.Coherent.Power.Composition
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Bounds
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Distributive
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence

/-! # Factored finite power differences of coherent names -/

public section

namespace Purelib.Approximation.Gaussian.Name.Coherent.Power

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq_one normSq_zero)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence (coherentMul_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)

/-- Power an actual product with one exact scalar, keeping the other coherent factor unchanged. -/
def namedPower_exact_mul (value : Canonical) (named : CoherentNamed) (exponent : Nat) :
    NamedEquivalent (namedPower ((Coherence.exact value).mul named) exponent).name
      ((Coherence.exact (value ^ exponent)).mul (namedPower named exponent)).name :=
  (namedPower_product (Coherence.exact value) named exponent).trans
    (coherentMul_respects (namedPower (Coherence.exact value) exponent) (Coherence.exact (value ^ exponent))
      (namedPower named exponent) (namedPower named exponent) (namedPower_exact value exponent)
      (NamedEquivalent.refl _))

set_option genInjectivity false in
/-- The original coherent powers and a regular difference factor at the same exponent.

The source and principal powers retain their exact constructors. Their
operational comparison factors the difference using the same supplied
coherent multiplier, including at exponent zero.
-/
structure FactoredDifference (source principal factor : CoherentNamed) (exponent : Nat) where
  /-- The retained source power at the requested exponent. -/
  left : CoherentNamed
  /-- The source power is literally `namedPower source exponent`. -/
  left_eq : left = namedPower source exponent
  /-- The retained principal power at the requested exponent. -/
  right : CoherentNamed
  /-- The principal power is literally `namedPower principal exponent`. -/
  right_eq : right = namedPower principal exponent
  /-- The regular difference correction factor multiplying the supplied factor. -/
  correction : CoherentNamed
  /-- The operational comparison equating the source power to the principal power plus the factored correction. -/
  equivalent : NamedEquivalent left.name (right.add (factor.mul correction)).name

/-- Move a common factor outside a product while retaining all three original channels. -/
private def mul_swap_middle (left factor right : CoherentNamed) :
    NamedEquivalent (left.mul (factor.mul right)).name (factor.mul (left.mul right)).name :=
  (coherentMul_assoc left factor right).symm.trans
    ((coherentMul_respects (left.mul factor) (factor.mul left) right right
      (coherentMul_comm left factor) (NamedEquivalent.refl _)).trans
      (coherentMul_assoc factor left right))

/-- Advance the two retained powers and the regular correction by one original product step. -/
private def FactoredDifference.successor (source principal factor error : CoherentNamed)
    (identity : NamedEquivalent source.name (principal.add (factor.mul error)).name) {exponent : Nat}
    (previous : FactoredDifference source principal factor exponent) :
    FactoredDifference source principal factor (exponent + 1) := by
  let left := previous.left
  let right := previous.right
  let old := previous.correction
  let leftNext := left.mul source
  let rightNext := right.mul principal
  let head := right.mul error
  let tail := old.mul source
  let correction := head.add tail
  have first := coherentMul_respects left (right.add (factor.mul old)) source source
    previous.equivalent (NamedEquivalent.refl _)
  have distributed := Distributive.coherentAdd_mul_right right (factor.mul old) source
  have principalStep := (coherentMul_respects right right source (principal.add (factor.mul error))
    (NamedEquivalent.refl _) identity).trans (Distributive.coherentMul_add_left right principal (factor.mul error))
  have remainderStep := coherentMul_assoc factor old source
  have second := coherentAdd_respects (right.mul source) (rightNext.add (right.mul (factor.mul error)))
    ((factor.mul old).mul source) (factor.mul tail) principalStep remainderStep
  have third := Add.coherentAdd_assoc rightNext (right.mul (factor.mul error)) (factor.mul tail)
  have factored := (coherentAdd_respects (right.mul (factor.mul error)) (factor.mul head)
    (factor.mul tail) (factor.mul tail) (mul_swap_middle right factor error) (NamedEquivalent.refl _)).trans
    (Distributive.coherentMul_add_left factor head tail).symm
  have last := coherentAdd_respects rightNext rightNext
    ((right.mul (factor.mul error)).add (factor.mul tail)) (factor.mul correction)
    (NamedEquivalent.refl _) factored
  exact ⟨leftNext, congrArg (fun value => value.mul source) previous.left_eq,
    rightNext, congrArg (fun value => value.mul principal) previous.right_eq, correction,
    first.trans (distributed.trans (second.trans (third.trans last)))⟩

/-- Power the original input comparison while keeping the same displayed common factor.

Both original powers advance structurally once per successor. The next
regular correction uses the preceding principal power and correction,
without dividing by the common factor or computing a power again.
-/
def FactoredDifference.build (source principal factor error : CoherentNamed)
    (identity : NamedEquivalent source.name (principal.add (factor.mul error)).name) :
    (exponent : Nat) → FactoredDifference source principal factor exponent
  | 0 => by
      let one := namedPower principal 0
      let zero := Coherence.exact 0
      have erased := coherentAdd_respects one one (factor.mul zero) zero (NamedEquivalent.refl _)
        (Mul.coherentMul_zero_right factor)
      exact ⟨namedPower source 0, rfl, one, rfl, zero,
        (erased.trans (Add.coherentAdd_zero_right one)).symm⟩
  | exponent + 1 =>
      successor source principal factor error identity (build source principal factor error identity exponent)

namespace FactoredDifference

/-- The uniform squared budgets for the retained principal power and its correction.

Both entries advance together. Their successor follows the same product
and sum as the original correction, with the bridge budgets of their
finite sample tails.
-/
@[expose] def bounds (source principal error : Rational) : Nat → Rational × Rational
  | 0 => (TailBound.centerUpper 1, TailBound.centerUpper 0)
  | exponent + 1 =>
      let previous := bounds source principal error exponent
      (TailBound.productUpper previous.1 principal,
        TailBound.sumUpper (TailBound.productUpper previous.1 error)
          (TailBound.productUpper previous.2 source))

/-- Both finite powered budgets are positive for nonnegative input ceilings. -/
theorem bounds_positive {source principal error : Rational}
    (sourceNonnegative : 0 ≤ source) (principalNonnegative : 0 ≤ principal) (errorNonnegative : 0 ≤ error) :
    (exponent : Nat) → 0 < (bounds source principal error exponent).1 ∧ 0 < (bounds source principal error exponent).2
  | 0 => ⟨TailBound.centerUpper_positive (by decide +kernel), TailBound.centerUpper_positive (by decide +kernel)⟩
  | exponent + 1 =>
      let previous := bounds_positive sourceNonnegative principalNonnegative errorNonnegative exponent
      ⟨TailBound.productUpper_positive previous.1.le principalNonnegative,
        TailBound.sumUpper_positive (TailBound.productUpper_positive previous.1.le errorNonnegative).le
          (TailBound.productUpper_positive previous.2.le sourceNonnegative).le⟩

/-- Build the original power difference with uniform magnitude bounds on its principal power and correction.

The supplied bounds use finite tails of the actual three original names.
The same successor retains the original powers and correction, then pays
the samples of that exact step with the corresponding tail budgets.
-/
def buildBounded (source principal factor error : CoherentNamed)
    (identity : NamedEquivalent source.name (principal.add (factor.mul error)).name)
    {sourceUpper principalUpper errorUpper : Rational} (sourceBound : TailBound source sourceUpper)
    (principalBound : TailBound principal principalUpper) (errorBound : TailBound error errorUpper) :
    (exponent : Nat) →
      (result : { value : FactoredDifference source principal factor exponent //
        value = build source principal factor error identity exponent }) ×
        TailBound result.val.right (bounds sourceUpper principalUpper errorUpper exponent).1 ×
        TailBound result.val.correction (bounds sourceUpper principalUpper errorUpper exponent).2
  | 0 => by
      have one : (Coherence.exact 1).name.process.centerBound ≤ 1 := normSq_one.le
      have zero : (Coherence.exact 0).name.process.centerBound ≤ 0 := normSq_zero.le
      exact ⟨⟨build source principal factor error identity 0, rfl⟩,
        TailBound.ofCenter (Coherence.exact 1) 1 one, TailBound.ofCenter (Coherence.exact 0) 0 zero⟩
  | exponent + 1 => by
      let previous := buildBounded source principal factor error identity sourceBound principalBound errorBound exponent
      let result := successor source principal factor error identity previous.1.val
      have same := congrArg (successor source principal factor error identity) previous.1.property
      exact ⟨⟨result, same⟩, previous.2.1.mul principalBound,
        (previous.2.1.mul errorBound).add (previous.2.2.mul sourceBound)⟩

end FactoredDifference

end Purelib.Approximation.Gaussian.Name.Coherent.Power

end
