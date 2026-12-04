module

public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Phase.Sort
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Triple
public import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Nat.Order
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring

/-! # A rational representative of coincident algebraic pair phases

At one paid common stage the outer pair ties at its exact rational
sample phase. The inner phase's paid error bounds a horizontal correction
of the original middle sample. The corrected reading stays strictly
inside its original horizontal owner interval.
-/

namespace Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange

open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Coordinates.Rotation (rotate)
open Norm.Basic (normSq)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Rotation

variable {first last : Rational} {aBox aOuterBox bBox cBox : Box} {a aOuter b c : AlgebraicReading}
  {ab : Crossing first last aBox bBox} {ac : Crossing first last aOuterBox cBox}

set_option genInjectivity false in
/-- A rational triple representative reading the actual original phase streams at one common stage. -/
public structure TripleSample (inner : ab.Phase a b) (outer : ac.Phase aOuter c) where
  /-- The paid common stage of both literal phase programs. -/
  stage : Nat
  /-- The exact horizontal translation of the actual middle sample. -/
  offset : Rational
  /-- The translation is the opposite original projected discrepancy at the outer sample time. -/
  offset_eq : offset = -readingGap (interpolate first last (outer.source.sample stage).re)
    (a.sample stage) (b.sample stage)
  /-- The corrected middle sample lies in the same original owner. -/
  inside : bBox.Contains (shiftReal (b.sample stage) offset)
  /-- The corrected reading leaves strict room for both original Artin perturbations. -/
  room : bBox.xLower < (shiftReal (b.sample stage) offset).re ∧
    (shiftReal (b.sample stage) offset).re < bBox.xUpper
  /-- The outer readings tie exactly at their retained computed phase. -/
  outerTie : (rotate (interpolate first last (outer.source.sample stage).re) (a.sample stage)).re =
    (rotate (interpolate first last (outer.source.sample stage).re) (c.sample stage)).re
  /-- The corrected middle reading ties with those same outer samples. -/
  innerTie : (rotate (interpolate first last (outer.source.sample stage).re) (a.sample stage)).re =
    (rotate (interpolate first last (outer.source.sample stage).re) (shiftReal (b.sample stage) offset)).re

/-- A nonnegative quadrance ceiling plus one bounds the real coordinate of a real reading. -/
private theorem re_le_ceiling {reading : Canonical} {ceiling : Rational}
    (nonnegative : 0 ≤ ceiling) (bound : normSq reading ≤ ceiling) (real : reading.im = 0) :
    reading.re ≤ ceiling + 1 := by
  have ceilingPositive := Arithmetic.add_pos_of_nonneg_of_pos_direct nonnegative
    (by decide +kernel : (0 : Rational) < 1)
  apply Arithmetic.le_of_sq_le_sq_direct ceilingPositive.le
  have coordinate : reading.re ^ 2 = normSq reading := by
    unfold normSq
    rw [real]
    ring1
  have paid : ceiling ≤ (ceiling + 1) ^ 2 := by
    have one : 0 ≤ ceiling + 1 := ceilingPositive.le
    have extra : 0 ≤ ceiling * ceiling + (ceiling + 1) :=
      (show (0 : Rational) = 0 + 0 by ring1).le.trans
        (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct nonnegative nonnegative) one)
    exact Arithmetic.le_of_sub_nonneg_direct (extra.trans_eq (by ring1))
  exact coordinate.le.trans (bound.trans paid)

/-- A paid phase comparison computes a rational triple representative inside the original owner boxes.

The two outer samples remain fixed. Only the middle sample is adjusted,
and the explicit positive margin pays the correction and leaves room on
both sides. The supplied comparison is operational equality of the exact
phase owners and is used to select the common finite stage.
-/
public def tripleSample (inner : ab.Phase a b) (outer : ac.Phase aOuter c)
    (same : NamedEquivalent inner.value.name outer.value.name)
    (sharedLeft : ∀ stage, aOuter.sample stage = a.sample stage)
    (start : Nat) (margin : Rational) (marginPositive : 0 < margin)
    (slack : ∀ index, start ≤ index →
      bBox.xLower + margin ≤ (b.sample index).re ∧ (b.sample index).re + margin ≤ bBox.xUpper) :
    TripleSample inner outer := by
  let ceiling := inner.total.val.centerBound + 1
  have ceilingPositive : 0 < ceiling := Arithmetic.add_pos_of_nonneg_of_pos_direct
    inner.total.val.centerBound_nonneg (by decide +kernel)
  let half := margin / 2
  have halfPositive : 0 < half := Field.div_pos_direct marginPositive (by decide +kernel)
  let eps := half / ceiling
  have epsPositive : 0 < eps := Field.div_pos_direct halfPositive ceilingPositive
  have accuracyPositive : 0 < eps ^ 2 := (Arithmetic.mul_pos_direct epsPositive epsPositive).trans_eq (by ring1)
  let equivalent := (Equivalent.toNamed_sampling inner.source.toApproximation).symm.trans
    (Equivalent.trans same (Equivalent.toNamed_sampling outer.source.toApproximation))
  let compared := equivalent.compare start start (eps ^ 2) accuracyPositive
  let stage := max compared.leftIndex compared.rightIndex
  have leftLater := Data.Nat.Order.le_max_left compared.leftIndex compared.rightIndex
  have rightLater := Data.Nat.Order.le_max_right compared.leftIndex compared.rightIndex
  have paid := compared.close (leftLater := stage) (rightLater := stage) leftLater rightLater
  let time := (outer.source.sample stage).re
  let error := (inner.source.sample stage).re - time
  have squares : error ^ 2 ≤ eps ^ 2 := by
    have displayed : error ^ 2 = normSq (inner.source.sample stage - outer.source.sample stage) := by
      unfold error time normSq
      rw [inner.sample, outer.sample, Basic.sub_re, Basic.sub_im]
      ring1
    exact displayed.le.trans paid.le
  have errorUpper := Arithmetic.le_of_sq_le_sq_direct epsPositive.le squares
  have errorLower := Arithmetic.neg_le_of_sq_le_sq_direct epsPositive.le squares
  let total := (inner.total.val.sample stage).re
  have totalPositive : 0 < total := inner.floor_pos.trans_le (inner.total_floor stage)
  have totalBound : total ≤ ceiling := re_le_ceiling inner.total.val.centerBound_nonneg
    (inner.total.val.sample_bounded stage) (congrArg Canonical.im (inner.total_sample stage))
  have radius : eps * total ≤ half :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct totalBound epsPositive.le).trans_eq
      (Fraction.Field.div_mul_cancel_of_ne half ceiling ceilingPositive.ne')
  let offset := -readingGap (interpolate first last time) (a.sample stage) (b.sample stage)
  have gap_eq : readingGap (interpolate first last time) (a.sample stage) (b.sample stage) = error * total := by
    have actual := ab.inversion.readingGap_factor (inner.leftInside stage) (inner.rightInside stage) time
    unfold error total
    rw [inner.sample, inner.total_sample]
    exact actual
  have offsetLower : -half ≤ offset := by
    unfold offset
    rw [gap_eq]
    exact Arithmetic.neg_le_neg_direct
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct errorUpper totalPositive.le).trans radius)
  have offsetUpper : offset ≤ half := by
    unfold offset
    rw [gap_eq]
    have lower := Arithmetic.mul_le_mul_of_nonneg_right_direct errorLower totalPositive.le
    exact (Arithmetic.neg_le_neg_direct lower).trans ((show -(-eps * total) = eps * total by ring1).le.trans radius)
  have marginPaid := slack stage (compared.left_ge.trans leftLater)
  let shifted := shiftReal (b.sample stage) offset
  have margin_eq : margin = half + half := by
    have cancel := Fraction.Field.div_mul_cancel_of_ne margin 2 (by decide +kernel)
    exact cancel.symm.trans (by change half * 2 = half + half; ring1)
  have stillLeft : bBox.xLower < shifted.re := by
    have paidLeft := Arithmetic.add_le_add_direct marginPaid.1 offsetLower
    have normalized : bBox.xLower + half ≤ shifted.re := by
      change bBox.xLower + half ≤ (b.sample stage).re + offset
      exact (show bBox.xLower + half = (bBox.xLower + margin) + -half by rw [margin_eq]; ring1).le.trans paidLeft
    have strict := Arithmetic.add_lt_add_left_direct halfPositive bBox.xLower
    rw [show bBox.xLower + 0 = bBox.xLower by ring1] at strict
    exact strict.trans_le normalized
  have stillRight : shifted.re < bBox.xUpper := by
    calc
      shifted.re ≤ (b.sample stage).re + half := Arithmetic.add_le_add_direct le_rfl offsetUpper
      _ < (b.sample stage).re + margin := by
        apply Arithmetic.add_lt_add_left_direct
        rw [margin_eq]
        have strict := Arithmetic.add_lt_add_left_direct halfPositive half
        rw [show half + 0 = half by ring1] at strict
        exact strict
      _ ≤ bBox.xUpper := marginPaid.2
  have bInside := inner.rightInside stage
  refine ⟨stage, offset, rfl, ⟨stillLeft.le, stillRight.le, bInside.2.2⟩, ⟨stillLeft, stillRight⟩, ?_, ?_⟩
  · have tied := (ac.inversion.reading_eq_iff (outer.leftInside stage) (outer.rightInside stage) time).mpr
      (congrArg Canonical.re (outer.sample stage))
    rw [sharedLeft stage] at tied
    exact tied
  · rw [shiftReal_rotate_real]
    unfold offset readingGap
    ring1

namespace PhaseOrder.Group

universe u

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Fin.Product

set_option genInjectivity false in
/-- Three specified entries of one simultaneous class, with original labels forming a triangle. -/
public structure Triangle {count : Nat} {Item : Type u} {source : Item → GeometricApproximation}
    (code : Item → Fin (count * count)) (group : Group source) where
  /-- The original first and middle occurrence. -/
  inner : Fin group.entries.length
  /-- The original outer occurrence. -/
  outer : Fin group.entries.length
  /-- The original middle and final occurrence. -/
  final : Fin group.entries.length
  /-- The two first occurrences start at the same original label. -/
  sameLeft : Code.left (m := count) (n := count) (code (group.entries.get outer).1) =
    Code.left (m := count) (n := count) (code (group.entries.get inner).1)
  /-- The third occurrence starts at the middle original label. -/
  sameMiddle : Code.left (m := count) (n := count) (code (group.entries.get final).1) =
    Code.right (m := count) (n := count) (code (group.entries.get inner).1)
  /-- The third occurrence ends at the final original label. -/
  sameRight : Code.right (m := count) (n := count) (code (group.entries.get final).1) =
    Code.right (m := count) (n := count) (code (group.entries.get outer).1)

end PhaseOrder.Group

end Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange
