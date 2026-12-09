module

public import Purelib.Polynomial.Dense.Gaussian.Interpolation
public import Purelib.Data.Vector.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.List.Search
import Purelib.Data.List.OfFn.Basic
import Init.Data.List.OfFn
import Init.Data.List.Lemmas
import Purelib.Tactic.Ring

/-!
# Positive node thresholds for original interpolation expansions

One positive evaluation on the rational unit disk pays an explicit positive
threshold at some original interpolation node. The original ordered index
search reads the supplied value vector and retains its first accepted index
and exact successful-search equality. The bound uses the same supplied
synthetic expansion without division replay or polynomial reevaluation.
-/

namespace Purelib.Polynomial.Dense.Gaussian.Interpolation

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Data.List

/-- A positive evaluation budget pays a strict sample threshold through the original finite amplification.

The twofold positive amplification increment leaves a strict margin even
when the original amplification is zero. The displayed scalar can be paid
before any node search is performed.
-/
@[expose] public def nodeThreshold (beta radius separation : Rational) (count : Nat) : Rational :=
  beta / (2 * (amplification radius separation count + 1))

/-- A positive evaluation and the original radius and separation bounds give a positive node threshold. -/
public theorem nodeThreshold_positive {beta radius separation : Rational}
    (radiusNonnegative : 0 ≤ radius) (separationPositive : 0 < separation)
    (betaPositive : 0 < beta) (count : Nat) :
    0 < nodeThreshold beta radius separation count :=
  Field.div_pos_direct betaPositive
    (Arithmetic.mul_pos_direct (by decide)
      (Arithmetic.add_pos_of_nonneg_of_pos_direct
        (amplification_nonnegative radiusNonnegative separationPositive count) (by decide)))

/-- The paid threshold times the same original amplification is strictly below the positive evaluation budget. -/
public theorem nodeThreshold_mul_amplification_lt {beta radius separation : Rational}
    (radiusNonnegative : 0 ≤ radius) (separationPositive : 0 < separation)
    (betaPositive : 0 < beta) (count : Nat) :
    nodeThreshold beta radius separation count * amplification radius separation count < beta := by
  let scale := amplification radius separation count
  have nonnegative : 0 ≤ scale := amplification_nonnegative radiusNonnegative separationPositive count
  have denominatorPositive : 0 < 2 * (scale + 1) :=
    Arithmetic.mul_pos_direct (by decide)
      (Arithmetic.add_pos_of_nonneg_of_pos_direct nonnegative (by decide))
  have incrementPositive : 0 < scale + 2 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct nonnegative (by decide)
  have smaller : scale < 2 * (scale + 1) := by
    calc
      scale = scale + 0 := by ring1
      _ < scale + (scale + 2) := Arithmetic.add_lt_add_left_direct incrementPositive scale
      _ = 2 * (scale + 1) := by ring1
  have quotientBound : (beta * scale) / (2 * (scale + 1)) < beta :=
    (Field.div_lt_iff_pos denominatorPositive).mpr
      (Arithmetic.mul_lt_mul_of_pos_left_direct betaPositive smaller)
  have productEq : nodeThreshold beta radius separation count * scale =
      (beta * scale) / (2 * (scale + 1)) := by
    change (beta / (2 * (scale + 1))) * scale = (beta * scale) / (2 * (scale + 1))
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  exact productEq.trans_lt quotientBound

namespace Expansion

/-- The same original expansion excludes a uniform retained-reading bound at its paid positive threshold. -/
private theorem not_all_readings_le_threshold {polynomial : CoefficientPolynomial} {nodes : List Canonical}
    (expansion : Expansion polynomial nodes) (readings : Data.Vector Canonical nodes.length)
    (reading_eq : ∀ index : Fin nodes.length,
      readings.get index = polynomial.eval (nodes[index.val]'index.isLt))
    {beta threshold radius separation : Rational}
    (radiusNonnegative : 0 ≤ radius) (separationPositive : 0 < separation)
    (lengthBound : polynomial.coeffs.length ≤ nodes.length)
    (nodeBounds : ∀ node ∈ nodes, Norm.Basic.normSq node ≤ radius)
    (separated : nodes.Pairwise (fun left right => separation ≤ Norm.Basic.normSq (left - right)))
    {point : Canonical} (unitDisk : Norm.Basic.normSq point ≤ 1)
    (value_eq : beta = Norm.Basic.normSq (polynomial.eval point)) (betaPositive : 0 < beta)
    (threshold_eq : threshold = nodeThreshold beta radius separation nodes.length) :
    ¬ ∀ index : Fin nodes.length, Norm.Basic.normSq (readings.get index) ≤ threshold := by
  intro samples
  have nodeSamples : ∀ node ∈ nodes, Norm.Basic.normSq (polynomial.eval node) ≤ threshold := by
    intro node member
    obtain ⟨position, bound, same⟩ := List.getElem_of_mem member
    let index : Fin nodes.length := ⟨position, bound⟩
    have evaluation_eq : readings.get index = polynomial.eval node :=
      (reading_eq index).trans (congrArg polynomial.eval same)
    exact (congrArg Norm.Basic.normSq evaluation_eq).symm.trans_le (samples index)
  have thresholdPositive : 0 < threshold := threshold_eq.symm ▸
    nodeThreshold_positive radiusNonnegative separationPositive betaPositive nodes.length
  have upper := expansion.normSq_eval_le radiusNonnegative separationPositive thresholdPositive.le
    lengthBound nodeBounds separated nodeSamples unitDisk
  have betaUpper : beta ≤ threshold * amplification radius separation nodes.length := value_eq.trans_le upper
  have payment : threshold * amplification radius separation nodes.length < beta := threshold_eq.symm ▸
    nodeThreshold_mul_amplification_lt radiusNonnegative separationPositive betaPositive nodes.length
  exact payment.2 betaUpper

/-- Select the first original node index whose retained polynomial reading exceeds the paid positive threshold.

The actual polynomial, nodes, reading vector, beta and threshold are supplied
values. The original index search reads the supplied vector in increasing
order, without evaluating the polynomial or rebuilding the expansion. The
result retains the original index, its strict saved-reading bound, its exact
polynomial readback and the same search's first-success equality.
-/
public def selectNodeAboveThreshold (polynomial : CoefficientPolynomial) (nodes : List Canonical)
    (expansion : Expansion polynomial nodes) (readings : Data.Vector Canonical nodes.length)
    (reading_eq : ∀ index : Fin nodes.length,
      readings.get index = polynomial.eval (nodes[index.val]'index.isLt))
    (beta threshold radius separation : Rational)
    (radiusNonnegative : 0 ≤ radius) (separationPositive : 0 < separation)
    (lengthBound : polynomial.coeffs.length ≤ nodes.length)
    (nodeBounds : ∀ node ∈ nodes, Norm.Basic.normSq node ≤ radius)
    (separated : nodes.Pairwise (fun left right => separation ≤ Norm.Basic.normSq (left - right)))
    (point : Canonical) (unitDisk : Norm.Basic.normSq point ≤ 1)
    (value_eq : beta = Norm.Basic.normSq (polynomial.eval point)) (betaPositive : 0 < beta)
    (threshold_eq : threshold = nodeThreshold beta radius separation nodes.length) :
    {index : Fin nodes.length //
      threshold < Norm.Basic.normSq (readings.get index) ∧
      readings.get index = polynomial.eval (nodes[index.val]'index.isLt) ∧
      (List.ofFn fun position : Fin nodes.length => position).find?
        (fun candidate => decide (threshold < Norm.Basic.normSq (readings.get candidate))) = some index} := by
  let count := nodes.length
  let indices := List.ofFn fun index : Fin count => index
  let keep := fun index : Fin count => decide (threshold < Norm.Basic.normSq (readings.get index))
  match outcome : indices.find? keep with
  | some index =>
      have accepted := Search.find?_eq_some_accepts_certificate outcome
      change decide (threshold < Norm.Basic.normSq (readings.get index)) = true at accepted
      exact ⟨index, of_decide_eq_true accepted, reading_eq index, rfl⟩
  | none =>
      have samples : ∀ index : Fin nodes.length, Norm.Basic.normSq (readings.get index) ≤ threshold := by
        intro index
        apply Arithmetic.le_of_not_gt_direct
        intro above
        have member : index ∈ indices := OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩
        have rejected := Search.find?_eq_none.mp outcome index member
        have accepted : keep index = true := decide_eq_true above
        exact Bool.noConfusion (rejected.symm.trans accepted)
      exact (not_all_readings_le_threshold expansion readings reading_eq radiusNonnegative separationPositive
        lengthBound nodeBounds separated unitDisk value_eq betaPositive threshold_eq samples).elim

/-- Some original bounded node occurrence has polynomial quadrance above the same paid threshold.

The witness is the index returned by the same retained-reading search. Its
readback supplies the original polynomial value at that exact occurrence;
no unindexed value search or named-tail apartness follows from this bound.
-/
public theorem exists_index_above_threshold (polynomial : CoefficientPolynomial) (nodes : List Canonical)
    (expansion : Expansion polynomial nodes) (readings : Data.Vector Canonical nodes.length)
    (reading_eq : ∀ index : Fin nodes.length,
      readings.get index = polynomial.eval (nodes[index.val]'index.isLt))
    (beta threshold radius separation : Rational)
    (radiusNonnegative : 0 ≤ radius) (separationPositive : 0 < separation)
    (lengthBound : polynomial.coeffs.length ≤ nodes.length)
    (nodeBounds : ∀ node ∈ nodes, Norm.Basic.normSq node ≤ radius)
    (separated : nodes.Pairwise (fun left right => separation ≤ Norm.Basic.normSq (left - right)))
    (point : Canonical) (unitDisk : Norm.Basic.normSq point ≤ 1)
    (value_eq : beta = Norm.Basic.normSq (polynomial.eval point)) (betaPositive : 0 < beta)
    (threshold_eq : threshold = nodeThreshold beta radius separation nodes.length) :
    ∃ index : Fin nodes.length,
      threshold < Norm.Basic.normSq (polynomial.eval (nodes[index.val]'index.isLt)) := by
  let selected := selectNodeAboveThreshold polynomial nodes expansion readings reading_eq beta threshold radius
    separation radiusNonnegative separationPositive lengthBound nodeBounds separated point unitDisk value_eq
    betaPositive threshold_eq
  exact ⟨selected.val, selected.property.1.trans_eq (congrArg Norm.Basic.normSq selected.property.2.1)⟩

end Expansion
end Purelib.Polynomial.Dense.Gaussian.Interpolation
