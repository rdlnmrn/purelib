module

public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Phase.Comparison
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Nat.Order
import Purelib.Tactic.Ring

/-! # Stable order of the actual phase samples

A positive lower bound for the squared phase difference pays a finite
accuracy request on its original geometric source. The real sign at that
stage cannot change at later stages and pays a rational signed gap.
-/

namespace Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange

open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Provenance
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Gaussian
open Basic (Canonical)
open Norm.Basic (normSq)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Rotation (AlgebraicReading)

set_option genInjectivity false in
/-- Two literal phase programs are ordered with a positive real gap after a finite stage. -/
public structure Earlier (first second : GeometricApproximation) where
  /-- The actual common stage at which the real gap is available. -/
  stage : Nat
  /-- A retained positive rational bound for that displacement. -/
  gap : Rational
  /-- The common lower bound is strictly positive. -/
  positive : 0 < gap
  /-- The bound concerns the same original sample programs at every later common stage. -/
  lower : ∀ {index}, stage ≤ index → gap ≤ (second.sample index).re - (first.sample index).re

namespace Earlier

/-- Every common stage at or beyond the paid stage has the certified strict real order. -/
public theorem order {first second : GeometricApproximation} (paid : Earlier first second)
    {index : Nat} (later : paid.stage ≤ index) : (first.sample index).re < (second.sample index).re :=
  Arithmetic.lt_of_sub_pos_direct (paid.positive.trans_le (paid.lower later))

/-- Compose two ordered pairs through the same literal middle phase program. -/
public def trans {first second third : GeometricApproximation} (ab : Earlier first second) (bc : Earlier second third) :
    Earlier first third where
  stage := max ab.stage bc.stage
  gap := ab.gap + bc.gap
  positive := Arithmetic.add_pos_of_pos_of_nonneg_direct ab.positive bc.positive.le
  lower := fun {index} later => by
    have afterAB := (Data.Nat.Order.le_max_left ab.stage bc.stage).trans later
    have afterBC := (Data.Nat.Order.le_max_right ab.stage bc.stage).trans later
    exact (Arithmetic.add_le_add_direct (ab.lower afterAB) (bc.lower afterBC)).trans_eq (by ring1)

/-- Two ordered original phases cannot have an operational equality certificate. -/
public theorem rejects {first second : GeometricApproximation} (paid : Earlier first second) :
    ¬ Nonempty (NamedEquivalent first.toApproximation.toNamed second.toApproximation.toNamed) := by
  intro ⟨same⟩
  have positive : 0 < paid.gap ^ 2 := (Arithmetic.mul_pos_direct paid.positive paid.positive).trans_eq (by ring1)
  let equivalent := (Equivalent.toNamed_sampling first.toApproximation).symm.trans
    (Equivalent.trans same (Equivalent.toNamed_sampling second.toApproximation))
  let compared := equivalent.compare paid.stage paid.stage (paid.gap ^ 2) positive
  let index := max compared.leftIndex compared.rightIndex
  have left := Data.Nat.Order.le_max_left compared.leftIndex compared.rightIndex
  have right := Data.Nat.Order.le_max_right compared.leftIndex compared.rightIndex
  have distinct := Norm.Bounds.sq_le_normSq_sub_of_real_reverse paid.positive.le
    (paid.lower (compared.left_ge.trans left))
  exact (compared.close (leftLater := index) (rightLater := index) left right).2 distinct

end Earlier

set_option genInjectivity false in
/-- A phase comparison retains either strict orientation or operational equality. -/
public inductive PhaseOrder (first second : GeometricApproximation) where
  /-- The first literal phase is strictly earlier. -/
  | earlier (paid : Earlier first second)
  /-- The original phases have an exact named comparison. -/
  | simultaneous (same : NamedEquivalent first.toApproximation.toNamed second.toApproximation.toNamed)
  /-- The second literal phase is strictly earlier. -/
  | later (paid : Earlier second first)

namespace PhaseProducts

variable {first last : Rational} {aBox bBox cBox dBox : Box}
  {ab : Crossing first last aBox bBox} {cd : Crossing first last cBox dBox}
  {a b c d : AlgebraicReading}
  {left : ab.Phase a b} {right : cd.Phase c d}

/-- At each stage the original phase difference is exactly real. -/
private theorem realDifference (index : Nat) :
    (left.source.sub right.source).sample index =
      (⟨(left.source.sample index).re - (right.source.sample index).re, 0⟩ : Canonical) := by
  rw [GeometricApproximation.sub_sample]
  apply Basic.ext
  · exact Basic.sub_re _ _
  · rw [Basic.sub_im, left.sample, right.sample]
    change (0 : Rational) - 0 = 0
    ring1

/-- At every common stage the phase difference quadrance is the square of its real coordinate. -/
private theorem differenceNorm (index : Nat) :
    normSq (left.source.sample index - right.source.sample index) =
      ((left.source.sample index).re - (right.source.sample index).re) ^ 2 := by
  rw [← GeometricApproximation.sub_sample, realDifference]
  unfold normSq
  ring1

/-- A squared difference floor bounds the rational gap used in either strict branch. -/
private theorem minSquare (lower : Rational) (positive : 0 < lower) : (min lower 1) ^ 2 ≤ lower := by
  have bounded := Fraction.Order.Basic.min_le_left lower 1
  have one := Fraction.Order.Basic.min_le_right lower 1
  have nonnegative : 0 ≤ min lower 1 := Fraction.Order.Basic.le_min positive.le (by decide +kernel)
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct one nonnegative
  have same : (min lower 1) ^ 2 = min lower 1 * min lower 1 := by ring1
  exact same.le.trans (paid.trans_eq (by ring1)) |>.trans bounded

/-- Choose one certified orientation using the actual positive gap carried by the comparison. -/
public def Apart.order {products : PhaseProducts left right} {prepared}
    (apart : products.Apart prepared) : PhaseOrder left.source right.source := by
  let sqGap := (prepared.apart.certificate.lowerSq / 4) / products.denominatorCeiling
  let source := left.source.sub right.source
  let stage := Search.firstQuarterBelow source.errorScale apart.stage sqGap
  have after : apart.stage ≤ stage := Search.firstQuarterBelow_ge _ _ _
  have allowance := Search.firstQuarterBelow_accurate source.errorScale source.errorScale_nonneg apart.stage
    sqGap apart.positive
  let x := (left.source.sample stage).re - (right.source.sample stage).re
  have xPaid : sqGap ≤ x ^ 2 := (apart.lower after).trans_eq (differenceNorm stage)
  have xNonzero : x ≠ 0 := by
    intro zero
    have impossible : sqGap ≤ 0 := xPaid.trans_eq (by rw [zero]; ring1)
    exact apart.positive.2 impossible
  have sameSign {index : Nat} (later : stage ≤ index) :
      0 < x * ((left.source.sample index).re - (right.source.sample index).re) := by
    apply Arithmetic.lt_of_not_ge_direct
    intro opposed
    have gap := Data.Rat.Bounds.Square.left_sq_le_sub_sq_of_mul_nonpos opposed
    have close : normSq (source.sample index - source.sample stage) < sqGap :=
      (source.later_close later).trans_lt allowance
    have squareDistance :
        (x - ((left.source.sample index).re - (right.source.sample index).re)) ^ 2 =
          normSq (source.sample index - source.sample stage) := by
      change _ = normSq ((left.source.sub right.source).sample index - (left.source.sub right.source).sample stage)
      rw [realDifference index, realDifference stage]
      unfold normSq x
      rw [Basic.sub_re, Basic.sub_im]
      ring1
    exact close.2 (xPaid.trans (gap.trans_eq squareDistance))
  let gap := min sqGap 1
  have gapPositive : 0 < gap := Fraction.Order.Basic.lt_min apart.positive (by decide +kernel)
  by_cases forward : x < 0
  · apply PhaseOrder.earlier
    refine ⟨stage, gap, gapPositive, ?_⟩
    intro index later
    have negative : (left.source.sample index).re - (right.source.sample index).re < 0 := by
      exact Arithmetic.negative_of_mul_pos_right_neg ((sameSign later).trans_eq (by ring1)) forward
    apply Arithmetic.le_of_sq_le_sq_direct (Arithmetic.sub_pos_direct (Arithmetic.lt_of_sub_neg_direct negative)).le
    have paid := (apart.lower (after.trans later)).trans_eq (differenceNorm index)
    exact (minSquare _ apart.positive).trans (paid.trans_eq (by ring1))
  · have xPositive : 0 < x :=
      ⟨Arithmetic.le_of_not_gt_direct forward, fun upper =>
        xNonzero (Fraction.Order.Basic.le_antisymm _ _ upper (Arithmetic.le_of_not_gt_direct forward))⟩
    apply PhaseOrder.later
    refine ⟨stage, gap, gapPositive, ?_⟩
    intro index later
    have laterPositive : 0 < (left.source.sample index).re - (right.source.sample index).re :=
      Arithmetic.positive_of_mul_pos_right_pos ((sameSign later).trans_eq (by ring1)) xPositive
    exact Arithmetic.le_of_sq_le_sq_direct laterPositive.le
      ((minSquare _ apart.positive).trans ((apart.lower (after.trans later)).trans_eq (differenceNorm index)))

/-- Read the original product verdict as an equality class or a stable signed phase order. -/
public def order (products : PhaseProducts left right) : PhaseOrder left.source right.source :=
  let result := products.compare
  match found : result.1.comparison with
  | .equal _ => .simultaneous (Eq.mp (congrArg products.Readback found) result.2)
  | .distinct prepared _ =>
      let paid : products.Apart prepared := Eq.mp (congrArg products.Readback found) result.2
      paid.order

end PhaseProducts

end Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange
