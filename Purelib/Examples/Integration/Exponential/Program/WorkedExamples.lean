module
import Purelib.Algebra.NatCast
public import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Schedule.PositiveStride
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
public import Purelib.Integration.Exponential.Cached
public import Purelib.Integration.Exponential.Equivalence.Policy
import Purelib.Integration.Exponential.Geometry.Policy
import Purelib.Integration.Exponential.Program
import Purelib.Integration.Exponential.Selection
import Purelib.Integration.Partition.QuadraticWeight

public import Purelib.Integration.Exponential.Equivalence.Existing
import Purelib.Integration.Exponential.Equivalence.Reference
import Purelib.Integration.Exponential.Uniform
import Mathlib.Algebra.Ring.Defs
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Sequence
import Purelib.CCL.Progressive.IntegrationPrograms
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Integration.CCL.Program
import Purelib.Integration.CertifiedProgram
import Purelib.Integration.Exponential.Polynomial.Source
import Purelib.Integration.Polynomial.Gaussian.Path.Allowance
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Integration.Polynomial.Gaussian.Segment.Basic
import Purelib.Integration.Program.Gaussian.Cached.Basic

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Integration.Exponential.Geometry

@[expose] public section

/-!
Exponential integration under fixed and varying partition policies.

The retained programs demonstrate automatic depth selection, quantitative
comparison of independently advanced readings and agreement with the
existing exponential-minus-one construction.
-/

namespace Purelib.Examples.Integration.Exponential.Program.WorkedExamples

open Purelib.Data.Nat.Schedule (PositiveStride)

open Purelib.Integration
open Purelib.Approximation
open Purelib.Approximation.Rational
open Purelib.Data
open Purelib
open Purelib.Data.Rat
open Purelib.Examples

/-- The positive stride encoded by zero initial offset and zero extra step. -/
def unitStride :
  PositiveStride := ⟨0, 0⟩
/-- The positive stride encoded by initial offset two and extra step one. -/
def offsetStride :
  PositiveStride := ⟨2, 1⟩
/-- The fixed exponential partition policy cut at one third. -/
def fixedPolicy :
  Policy := Policy.fixedCuts
  [1 / 3]
/-- The alternating exponential partition policy combining a growing uniform partition with a fixed quarter cut. -/
def varyingPolicy :
  Policy := .alternating (.uniform 1 1)
  (Policy.fixedCuts [1 / 4])

/-- The automatically deepened exponential integration program with fixed third cut and unit stride. -/
def fixedProgram := Exponential.Program.program
  fixedPolicy unitStride 0
/-- The automatically deepened exponential program using the alternating policy, offset stride and one extra depth. -/
def varyingProgram := Exponential.Program.program
  varyingPolicy
  offsetStride 1

/-- The fixed-policy selector first chooses depth one. -/
theorem first_selected_depth :
  (Exponential.Selection.selection fixedPolicy
  unitStride 0).depth = 1 := by decide
/-- The alternating-policy selector first chooses depth two. -/
theorem other_first_depth :
  (Exponential.Selection.selection varyingPolicy
  offsetStride 0).depth = 2 := by decide

/-- The first fixed-policy integral sample is five thirds. -/
theorem fixed_first_sample :
  fixedProgram.approximation.sample 0 = ⟨5 / 3, 0⟩ := by
  rw [fixedProgram, Exponential.Program.program_sample,
    first_selected_depth]
  decide

/-- The first alternating-policy integral sample is 41/24. -/
theorem varying_first_sample :
  varyingProgram.approximation.sample 0 = ⟨41 / 24, 0⟩ := by
  rw [varyingProgram, Exponential.Program.program_sample,
    other_first_depth]
  decide +kernel

/-- The two policies produce different first integral samples. -/
theorem distinct_coarse_samples :
  fixedProgram.approximation.sample 0 ≠
  varyingProgram.approximation.sample 0 := by
  rw [fixed_first_sample,
    varying_first_sample]
  decide +kernel

/-- The actual fixed-program cell allowance is bounded by the requested stage quarter-radius. -/
theorem actual_model_allowances (stage : Nat) :
    (fixedProgram.stage stage).model.aggregateAllowance ≤
      quarterRadius 10 stage := by
  have allowance := (fixedProgram.stage stage).allowance_eq
  change (fixedProgram.stage stage).allowance =
    (fixedProgram.stage stage).model.aggregateAllowance at allowance
  rw [← allowance]
  exact fixedProgram.modelAllowance_le stage

/-- Six tiny intervals and one interval 1,018 times as wide force the
selector to absorb an amplification greater than four. -/
def highlyUnevenPolicy :
  Policy :=
  Policy.fixedCuts [1 / 1024, 2 / 1024, 3 / 1024, 4 / 1024, 5 / 1024, 6 / 1024]

/-- The automatically deepened program retaining the seven-cell highly unequal partition policy. -/
def highlyUnevenProgram :=
  Exponential.Program.program highlyUnevenPolicy
  unitStride 0

/-- The highly unequal partition has exact amplification 3627155/524288. -/
theorem highly_uneven_amplification :
    Partition.QuadraticWeight.amplification
      (Policy.partitions highlyUnevenPolicy 0) =
        Fraction.Cast.fromInt 3627155 /
          Fraction.Cast.fromInt 524288 := by
  decide +kernel

/-- The highly unequal policy first selects depth two. -/
theorem highly_uneven_selected_depth :
    (Exponential.Selection.selection highlyUnevenPolicy
      unitStride 0).depth = 2 := by
  decide +kernel

/-- Even one ordinary degree increment is insufficient here.  The actual
constructor supplies the additional depth without a caller's error bound. -/
theorem highly_uneven_one_increment_insufficient
  :
    quarterRadius 10 0 <
      (Exponential.Cached.compile 1
        (Policy.partitions highlyUnevenPolicy 0)
          0).allowance := by
  rw [Exponential.Cached.compile_allowance,
    highly_uneven_amplification]
  decide +kernel

/-- The actual highly unequal model allowance meets the requested stage quarter-radius. -/
theorem highly_uneven_actual_model_allowances
  (stage : Nat) :
    (highlyUnevenProgram.stage stage).model.aggregateAllowance ≤
      quarterRadius 10 stage := by
  have allowance := (highlyUnevenProgram.stage stage).allowance_eq
  change (highlyUnevenProgram.stage stage).allowance =
    (highlyUnevenProgram.stage
      stage).model.aggregateAllowance at allowance
  rw [← allowance]
  exact highlyUnevenProgram.modelAllowance_le stage

/-- A retained finite equivalence comparison between the fixed and alternating integration programs. -/
def agreement : Gaussian.Equivalence.Equivalent
    fixedProgram.approximation
      varyingProgram.approximation :=
  Exponential.Equivalence.Policy.programs_equivalent fixedPolicy
    varyingPolicy
    unitStride
    offsetStride 0 1

/-- Compare the retained programs with unit tolerance and initial floors zero. -/
def compareOne :=
  agreement.compare 0 0 1 (by decide)
/-- Compare the retained programs with tolerance one hundredth and floors one and two. -/
def compareHundredth :=
  agreement.compare 1 2 (1 / 100)
    (by
      apply Fraction.Order.Field.div_pos_direct
      · decide
      · exact Fraction.Cast.Order.natCast_pos_direct (n := 100) (by decide))
/-- Compare the retained programs with tolerance one ten-thousandth and floors two and three. -/
def compareTenThousandth :=
  agreement.compare 2 3 (1 / 10000)
    (by
      apply Fraction.Order.Field.div_pos_direct
      · decide
      · exact Fraction.Cast.Order.natCast_pos_direct (n := 10000) (by decide))

/-- The bounded scan returns at or before any accurate stage no earlier than its start. -/
private theorem scanFirstBelow_le_accurate (scale target : Fraction.Rational) (last : Nat)
    (accurate : quarterRadius scale last < target) :
    ∀ (fuel start : Nat), start ≤ last →
      Geometric.Search.scanFirstBelow scale target start fuel ≤ last
  | 0, _, start_le => start_le
  | fuel + 1, start, start_le => by
    rewrite [Geometric.Search.scanFirstBelow]
    by_cases pays : quarterRadius scale start < target
    · rewrite [ite_eq_left pays]
      exact start_le
    · rewrite [ite_eq_right pays]
      have start_lt : start < last := Nat.lt_of_le_of_ne start_le fun same =>
        pays (same.symm ▸ accurate)
      exact scanFirstBelow_le_accurate scale target last accurate fuel (start + 1) start_lt

/-- A quarter-radius pays the divided unit request exactly when its power of four exceeds the cross product. -/
private theorem quarterRadius_lt_divided_unit (denominator index : Nat) (positive : 0 < denominator) :
    quarterRadius 10 index < (1 / (denominator : Fraction.Rational)) / 4 ↔
      10 * (denominator * 4) < 4 ^ index := by
  let den := (denominator : Fraction.Rational)
  let power := (4 : Fraction.Rational) ^ index
  have denominatorPositive : 0 < den := Fraction.Cast.Order.natCast_pos_direct positive
  have powerPositive : 0 < power := Fraction.Order.Arithmetic.pow_pos_direct (by decide) index
  have productPositive : 0 < den * 4 := Fraction.Order.Arithmetic.mul_pos_direct denominatorPositive (by decide)
  have scaled : ((1 / den) / 4) * power = power / (den * 4) := by
    change (((1 : Fraction.Rational) * den⁻¹) * (4 : Fraction.Rational)⁻¹) * power = power * (den * 4)⁻¹
    rewrite [Fraction.Field.one_mul, ← Fraction.Field.inv_mul_direct, Fraction.Field.mul_comm ((den * 4)⁻¹)]
    rfl
  have cross : quarterRadius 10 index < (1 / den) / 4 ↔
      10 * (den * 4) < power := by
    change (10 : Fraction.Rational) / power < (1 / den) / 4 ↔ 10 * (den * 4) < power
    exact (Fraction.Order.Field.div_lt_iff_pos powerPositive).trans
      (scaled ▸ Fraction.Order.Field.lt_div_iff_pos productPositive)
  have castProduct : ((10 * (denominator * 4) : Nat) : Fraction.Rational) = 10 * (den * 4) := by
    rewrite [Purelib.Algebra.NatCast.mul, Purelib.Algebra.NatCast.mul denominator]
    rfl
  have castPower : ((4 ^ index : Nat) : Fraction.Rational) = power := Purelib.Algebra.NatCast.pow 4 index
  rewrite [← castProduct, ← castPower] at cross
  exact cross.trans Fraction.Cast.Order.natCast_lt_iff_direct

/-- The original search selects the first stage whose power of four pays the divided unit request. -/
private theorem firstQuarterBelow_eq_succ (denominator start previous : Nat)
    (positive : 0 < denominator) (start_le : start ≤ previous + 1)
    (before : 4 ^ previous ≤ 10 * (denominator * 4))
    (accurate : 10 * (denominator * 4) < 4 ^ (previous + 1)) :
    Geometric.Search.firstQuarterBelow 10 start ((1 / (denominator : Fraction.Rational)) / 4) = previous + 1 := by
  let target := (1 / (denominator : Fraction.Rational)) / 4
  have targetPositive : 0 < target :=
    Fraction.Order.Field.div_pos_direct
      (Fraction.Order.Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct positive))
      (by decide)
  have before' : target ≤ quarterRadius 10 previous :=
    le_of_not_gt fun paid => (Nat.not_lt_of_ge before) ((quarterRadius_lt_divided_unit _ _ positive).mp paid)
  have accurate' := (quarterRadius_lt_divided_unit _ _ positive).mpr accurate
  apply Nat.le_antisymm
  · rewrite [Geometric.Search.firstQuarterBelow_eq_scan]
    exact scanFirstBelow_le_accurate 10 target (previous + 1) accurate' _ start start_le
  · apply Nat.succ_le_of_lt
    apply Nat.lt_of_not_ge
    intro earlier
    exact not_lt_of_ge (before'.trans (quarterRadius_antitone (by decide) earlier))
      (Geometric.Search.firstQuarterBelow_accurate 10 (by decide) start target targetPositive)

/-- Both reported indices come from the retained Horner quarter-radius search. -/
private theorem agreement_indices (left right : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    let comparison := agreement.compare left right target positive
    let index := Geometric.Search.firstQuarterBelow 10 (max left right) (target / 4)
    (comparison.leftIndex, comparison.rightIndex) = (index, index) :=
  rfl

/-- The displayed requests execute the finite synchronizer. -/
theorem synchronization_indices :
    [(compareOne.leftIndex,
      compareOne.rightIndex),
      (compareHundredth.leftIndex,
        compareHundredth.rightIndex),
      (compareTenThousandth.leftIndex,
        compareTenThousandth.rightIndex)] =
        [(3, 3), (6, 6), (10, 10)] := by
  let first := Geometric.Search.firstQuarterBelow 10 0 ((1 : Fraction.Rational) / 4)
  let second := Geometric.Search.firstQuarterBelow 10 2 ((1 / 100 : Fraction.Rational) / 4)
  let third := Geometric.Search.firstQuarterBelow 10 3 ((1 / 10000 : Fraction.Rational) / 4)
  rewrite [compareOne, compareHundredth, compareTenThousandth]
  rewrite [agreement_indices, agreement_indices, agreement_indices]
  change [(first, first), (second, second), (third, third)] = _
  have first_eq : first = 3 := firstQuarterBelow_eq_succ 1 0 2 (by decide) (by decide) (by decide) (by decide)
  have second_eq : second = 6 := firstQuarterBelow_eq_succ 100 2 5 (by decide) (by decide) (by decide) (by decide)
  have third_eq : third = 10 := firstQuarterBelow_eq_succ 10000 3 9 (by decide) (by decide) (by decide) (by decide)
  rewrite [first_eq, second_eq, third_eq]
  rfl

/-- Independently later samples remain within the paid one-hundredth squared-norm bound. -/
theorem independently_later_integrals {leftLater
  rightLater : Nat}
    (leftOrder : compareHundredth.leftIndex ≤ leftLater)
    (rightOrder : compareHundredth.rightIndex ≤ rightLater) :
    Gaussian.Norm.Basic.normSq
      (fixedProgram.approximation.sample leftLater -
        varyingProgram.approximation.sample rightLater) < 1 / 100 :=
  compareHundredth.close leftOrder rightOrder

/-- The fixed and alternating program output names are equivalent. -/
def output_agreement :
  Gaussian.Equivalence.NamedEquivalent
    fixedProgram.output.name
      varyingProgram.output.name :=
  Exponential.Equivalence.Policy.outputs_equivalent fixedPolicy
    varyingPolicy
    unitStride
    offsetStride 0 1

/-- The fixed integration output is equivalent to the existing exponential-minus-one name. -/
def existing_exponential_minus_one_agreement :
  Gaussian.Equivalence.NamedEquivalent
    fixedProgram.output.name
      Exponential.Equivalence.Reference.exponentialMinusOne :=
  Exponential.Equivalence.Existing.output_equivalent_existing fixedPolicy
    unitStride 0

/-- Every stage of every displayed uniform policy has quadratic-weight amplification one. -/
theorem arbitrary_uniform_policy_factor
  (initialExtra growth stage : Nat) :
    Partition.QuadraticWeight.amplification (Policy.partitions (.uniform initialExtra growth)
      stage) = 1 :=
  Exponential.Uniform.uniform_policy_amplification initialExtra growth stage

end Purelib.Examples.Integration.Exponential.Program.WorkedExamples

end
