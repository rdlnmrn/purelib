module

public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Bridge
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Bridge
import Purelib.Approximation.Gaussian.Sequence.Name.Exact
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Magnitude bounds on finite tails of coherent Gaussian names -/

public section

namespace Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed

open Purelib.Approximation.Gaussian.Equivalence (Comparison NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Sampling (approximation)
open Purelib.Approximation.Gaussian.Sequence.Name.Exact (exactNamedSample)
open Purelib.Approximation.Gaussian.Sequence.Arithmetic.Product
open Purelib.Approximation.Gaussian.Sequence.Arithmetic.Sum
open Purelib.Data.Gaussian
open Purelib.Data.Nat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Arithmetic.Product.Bridge (coherentMul_toSampled)
open Arithmetic.Sum.Bridge (coherentAdd_toSampled)

/-- A uniform strict squared-magnitude bound after one computed sample index of the original name. -/
abbrev TailBound (value : CoherentNamed) (upper : Rational) :=
  Comparison (approximation value.name) (approximation (Coherence.exact 0).name) 0 0 upper

namespace TailBound

variable {first last : CoherentNamed} {firstUpper lastUpper : Rational}

/-- The exact zero reference displays zero at every finite sample index. -/
private theorem zeroSample (index : Nat) : (approximation (Coherence.exact 0).name).sample index = 0 :=
  exactNamedSample 0 index

/-- Read the original sample magnitude at every later index of the retained comparison. -/
theorem normSq_lt (bound : TailBound first firstUpper) {index : Nat} (later : bound.leftIndex ≤ index) :
    Norm.Basic.normSq ((approximation first.name).sample index) < firstUpper := by
  have close := bound.close later (Nat.le_refl bound.rightIndex)
  rewrite [zeroSample bound.rightIndex, Basic.sub_zero] at close
  exact close

/-- A strict sample ceiling from the process's uniform center ceiling. -/
@[expose] def centerUpper (ceiling : Rational) : Rational := 2 * (1 + ceiling) + 1

/-- A nonnegative process ceiling gives a positive sample budget. -/
theorem centerUpper_positive {ceiling : Rational} (nonnegative : 0 ≤ ceiling) : 0 < centerUpper ceiling :=
  add_pos_of_pos_of_nonneg_direct
    (mul_pos_direct (by decide +kernel) (add_pos_of_pos_of_nonneg_direct (by decide +kernel) nonnegative))
    (by decide +kernel)

/-- Use a global center bound to bound the original name from its initial sample. -/
def ofCenter (value : CoherentNamed) (ceiling : Rational) (upper : value.name.process.centerBound ≤ ceiling) :
    TailBound value (centerUpper ceiling) :=
  ⟨0, 0, Nat.le_refl _, Nat.le_refl _, fun {index right} _ _ => by
    rewrite [zeroSample right, Basic.sub_zero]
    have bounded := (approximation value.name).sample_bounded index
    change Norm.Basic.normSq ((approximation value.name).sample index) ≤
      2 * (1 + value.name.process.centerBound) at bounded
    have larger := add_lt_add_left_direct (show (0 : Rational) < 1 by decide +kernel) (2 * (1 + ceiling))
    rewrite [_root_.add_zero] at larger
    exact (bounded.trans (mul_le_mul_of_nonneg_left_direct
      (add_le_add_direct (Purelib.Data.Rat.Fraction.Order.Basic.le_refl _) upper) (by decide +kernel))).trans_lt
      larger⟩

/-- Pull back a retained magnitude bound through an exact operational comparison of names. -/
def transport (equivalent : NamedEquivalent first.name last.name) (bound : TailBound last lastUpper) :
    TailBound first (2 * (1 + lastUpper)) :=
  (equivalent.compare 0 0 1 (by decide +kernel)).trans bound

/-- The product magnitude budget after a unit-accuracy bridge to the original pointwise products. -/
@[expose] def productUpper (first last : Rational) : Rational := 2 * (1 + first * last)

/-- The sum magnitude budget after a unit-accuracy bridge to the original pointwise sums. -/
@[expose] def sumUpper (first last : Rational) : Rational := 2 * (1 + 2 * (first + last))

/-- The product budget is positive for nonnegative operand budgets. -/
theorem productUpper_positive (first : 0 ≤ firstUpper) (last : 0 ≤ lastUpper) :
    0 < productUpper firstUpper lastUpper :=
  mul_pos_direct (by decide +kernel)
    (add_pos_of_pos_of_nonneg_direct (by decide +kernel) (mul_nonneg_direct first last))

/-- The sum budget is positive for nonnegative operand budgets. -/
theorem sumUpper_positive (first : 0 ≤ firstUpper) (last : 0 ≤ lastUpper) :
    0 < sumUpper firstUpper lastUpper :=
  mul_pos_direct (by decide +kernel)
    (add_pos_of_pos_of_nonneg_direct (by decide +kernel)
      (mul_nonneg_direct (by decide +kernel) (add_le_add_direct first last)))

/-- Bound the original stateful product using the synchronized finite tails of both operands. -/
def mul (left : TailBound first firstUpper) (right : TailBound last lastUpper) :
    TailBound (first.mul last) (productUpper firstUpper lastUpper) := by
  let after := Nat.max left.leftIndex right.leftIndex
  have afterLeft : left.leftIndex ≤ after := Order.le_max_left _ _
  have afterRight : right.leftIndex ≤ after := Order.le_max_right _ _
  let pointwise : Comparison (sampledProductApproximation first.name last.name)
      (approximation (Coherence.exact 0).name) 0 0 (firstUpper * lastUpper) :=
    ⟨after, 0, Nat.zero_le _, Nat.le_refl _, fun {index zeroIndex} later _ => by
      rewrite [sampledProductApproximation_sample, zeroSample zeroIndex, Basic.sub_zero,
        Norm.Basic.normSq_mul]
      exact (mul_le_mul_of_nonneg_right_direct (left.normSq_lt (afterLeft.trans later)).le
        (Norm.Basic.normSq_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left_direct left.target_positive (right.normSq_lt (afterRight.trans later)))⟩
  exact ((coherentMul_toSampled first last).compare 0 0 1 (by decide +kernel)).trans pointwise

/-- Bound the original stateful sum using the synchronized finite tails of both operands. -/
def add (left : TailBound first firstUpper) (right : TailBound last lastUpper) :
    TailBound (first.add last) (sumUpper firstUpper lastUpper) := by
  let after := Nat.max left.leftIndex right.leftIndex
  have afterLeft : left.leftIndex ≤ after := Order.le_max_left _ _
  have afterRight : right.leftIndex ≤ after := Order.le_max_right _ _
  let pointwise : Comparison (sampledSumApproximation first.name last.name)
      (approximation (Coherence.exact 0).name) 0 0 (2 * (firstUpper + lastUpper)) :=
    ⟨after, 0, Nat.zero_le _, Nat.le_refl _, fun {index zeroIndex} later _ => by
      rewrite [sampledSumApproximation_sample, zeroSample zeroIndex, Basic.sub_zero]
      exact (Norm.Bounds.normSq_add_le_two _ _).trans_lt
        (mul_lt_mul_of_pos_left_direct (by decide +kernel)
          (add_lt_add_direct (left.normSq_lt (afterLeft.trans later)) (right.normSq_lt (afterRight.trans later))))⟩
  exact ((coherentAdd_toSampled first last).compare 0 0 1 (by decide +kernel)).trans pointwise

end TailBound

end Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed

end
