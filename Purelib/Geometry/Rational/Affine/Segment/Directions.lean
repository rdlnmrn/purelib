module

public import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Balanced directions of successive rational segments

The sum of the two displacements normalized by their coordinate absolute
sums gives a common direction with quantitative incident projections.
Its squared norm is bounded independently of either segment's length.
-/

namespace Purelib.Geometry.Rational.Affine.Segment.ForwardDirection

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- The coordinate absolute sum is the retained rational length used for normalization. -/
@[expose] public def coordinateLength (source : Canonical) : Fraction.Rational :=
  Fraction.abs source.re + Fraction.abs source.im

/-- The coordinate absolute sum is nonnegative. -/
public theorem coordinateLength_nonnegative (source : Canonical) : 0 ≤ coordinateLength source :=
  (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (Arithmetic.abs_nonneg_direct source.re)
      (Arithmetic.abs_nonneg_direct source.im))

/-- Squared coordinate length bounds the original quadrance from above. -/
public theorem normSq_le_coordinateLength_sq (source : Canonical) :
    Gaussian.Norm.Basic.normSq source ≤ coordinateLength source ^ 2 := by
  have product := Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct source.re)
    (Arithmetic.abs_nonneg_direct source.im)
  have cross := Arithmetic.mul_nonneg_direct (by decide : (0 : Fraction.Rational) ≤ 2) product
  have bound := Arithmetic.add_le_add_right_direct cross (Gaussian.Norm.Basic.normSq source)
  calc
    Gaussian.Norm.Basic.normSq source = 0 + Gaussian.Norm.Basic.normSq source := by ring1
    _ ≤ 2 * (Fraction.abs source.re * Fraction.abs source.im) + Gaussian.Norm.Basic.normSq source := bound
    _ = coordinateLength source ^ 2 := by
      have realSquare := Bounds.Abs.abs_sq_direct source.re
      have imaginarySquare := Bounds.Abs.abs_sq_direct source.im
      unfold coordinateLength Gaussian.Norm.Basic.normSq
      calc
        _ = Fraction.abs source.re ^ 2 + Fraction.abs source.im ^ 2 +
            2 * (Fraction.abs source.re * Fraction.abs source.im) := by
          rewrite [realSquare, imaginarySquare]
          ring1
        _ = _ := by ring1

/-- Squared coordinate length is at most twice the original quadrance. -/
private theorem coordinateLength_sq_le_twice_normSq (source : Canonical) :
    coordinateLength source ^ 2 ≤ 2 * Gaussian.Norm.Basic.normSq source := by
  have bound := Bounds.Square.add_sq_le_two (Fraction.abs source.re) (Fraction.abs source.im)
  rewrite [Bounds.Abs.abs_sq_direct source.re, Bounds.Abs.abs_sq_direct source.im] at bound
  exact bound.trans_eq (by unfold Gaussian.Norm.Basic.normSq; ring1)

/-- A quadrance ceiling gives a rational coordinate length ceiling without a square root. -/
public theorem coordinateLength_le_of_normSq_le (source : Canonical) {quadrance : Fraction.Rational}
    (bounded : Gaussian.Norm.Basic.normSq source ≤ quadrance) :
    coordinateLength source ≤ 1 + 2 * quadrance := by
  let length := coordinateLength source
  have length_le : length ≤ 1 + length ^ 2 := by
    rcases Basic.le_total length 1 with small | large
    · exact small.trans ((show (1 : Fraction.Rational) = 1 + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.sq_nonneg_direct length)))
    · have scale := Arithmetic.mul_le_mul_of_nonneg_left_direct large (coordinateLength_nonnegative source)
      have square : length ≤ length ^ 2 := by
        calc
          length = length * 1 := by ring1
          _ ≤ length * length := scale
          _ = length ^ 2 := by ring1
      exact square.trans ((show length ^ 2 = 0 + length ^ 2 by ring1).trans_le
        (Arithmetic.add_le_add_direct (by decide) (Basic.le_refl _)))
  have squared := (coordinateLength_sq_le_twice_normSq source).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct bounded (by decide))
  exact length_le.trans (Arithmetic.add_le_add_direct (Basic.le_refl _) squared)

/-- A nonzero displacement has a strictly positive coordinate absolute sum. -/
private theorem coordinateLength_positive (source : Canonical) (nonzero : source ≠ 0) :
    0 < coordinateLength source := by
  refine ⟨coordinateLength_nonnegative source, ?_⟩
  intro nonpositive
  have zero := Basic.le_antisymm (coordinateLength source) 0 nonpositive (coordinateLength_nonnegative source)
  have bound := normSq_le_coordinateLength_sq source
  rewrite [zero] at bound
  have squareZero : (0 : Fraction.Rational) ^ 2 = 0 := by decide
  rewrite [squareZero] at bound
  exact (Gaussian.Norm.Basic.normSq_pos nonzero).not_ge bound

/-- Normalize one displacement using its coordinate absolute sum, computed once. -/
private def normalized (source : Canonical) : Canonical :=
  let inverse := (coordinateLength source)⁻¹
  ⟨source.re * inverse, source.im * inverse⟩

/-- The normalized displacement has its exact two scalar quotient readings. -/
private theorem normalized_read (source : Canonical) :
    normalized source = ⟨source.re / coordinateLength source, source.im / coordinateLength source⟩ := by
  apply Gaussian.Basic.ext
  · exact (Fraction.Field.div_eq_mul_inv_direct _ _).symm
  · exact (Fraction.Field.div_eq_mul_inv_direct _ _).symm

/-- A normalized nonzero displacement has squared norm at most one. -/
private theorem normalized_normSq_le_one (source : Canonical) (nonzero : source ≠ 0) :
    Gaussian.Norm.Basic.normSq (normalized source) ≤ 1 := by
  have positive := coordinateLength_positive source nonzero
  have realCancellation := Fraction.Field.div_mul_cancel_of_ne source.re (coordinateLength source) positive.ne'
  have imaginaryCancellation := Fraction.Field.div_mul_cancel_of_ne source.im (coordinateLength source)
    positive.ne'
  have identity : Gaussian.Norm.Basic.normSq (normalized source) * coordinateLength source ^ 2 =
      Gaussian.Norm.Basic.normSq source := by
    rewrite [normalized_read]
    unfold Gaussian.Norm.Basic.normSq
    calc
      _ = (source.re / coordinateLength source * coordinateLength source) ^ 2 +
          (source.im / coordinateLength source * coordinateLength source) ^ 2 := by ring1
      _ = _ := by rewrite [realCancellation, imaginaryCancellation]; ring1
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := coordinateLength source ^ 2) _
    (Arithmetic.pow_pos_direct positive 2)
  exact identity.trans_le ((normSq_le_coordinateLength_sq source).trans_eq (by ring1))

/-- The sum of a half and a negative quarter is the original quarter. -/
private theorem half_sub_quarter (source : Fraction.Rational) :
    source / 2 + -(source / 4) = source / 4 := by
  apply Fraction.Field.mul_right_cancel_of_ne (show (4 : Fraction.Rational) ≠ 0 by decide)
  calc
    _ = (source / 2 * 2) * 2 - source / 4 * 4 := by ring1
    _ = source := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne source 2 (by decide),
        Fraction.Field.div_mul_cancel_of_ne source 4 (by decide)]
      ring1
    _ = _ := (Fraction.Field.div_mul_cancel_of_ne source 4 (by decide)).symm

/-- A weak nonopposition allowance gives the balanced direction a quarter-length incoming projection. -/
private theorem incoming_bound (incoming outgoing : Canonical)
    (incomingNonzero : incoming ≠ 0) (outgoingNonzero : outgoing ≠ 0)
    (nonopposing : -(coordinateLength incoming * coordinateLength outgoing) / 4 ≤
      incoming.re * outgoing.re + incoming.im * outgoing.im) :
    coordinateLength incoming / 4 ≤
      incoming.re * (normalized incoming + normalized outgoing).re +
        incoming.im * (normalized incoming + normalized outgoing).im := by
  have incomingPositive := coordinateLength_positive incoming incomingNonzero
  have outgoingPositive := coordinateLength_positive outgoing outgoingNonzero
  have selfBound : coordinateLength incoming / 2 ≤
      Gaussian.Norm.Basic.normSq incoming / coordinateLength incoming := by
    apply (Field.le_div_iff_pos incomingPositive).mpr
    have bounded := coordinateLength_sq_le_twice_normSq incoming
    have halfBound : coordinateLength incoming ^ 2 / 2 ≤ Gaussian.Norm.Basic.normSq incoming :=
      (Field.div_le_iff_pos (show (0 : Fraction.Rational) < 2 by decide)).mpr
        (bounded.trans_eq (by ring1))
    exact (show (coordinateLength incoming / 2) * coordinateLength incoming =
      coordinateLength incoming ^ 2 / 2 by
        rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        ring1).trans_le halfBound
  have mixedBound : -(coordinateLength incoming / 4) ≤
      (incoming.re * outgoing.re + incoming.im * outgoing.im) / coordinateLength outgoing := by
    apply (Field.le_div_iff_pos outgoingPositive).mpr
    exact (show -(coordinateLength incoming / 4) * coordinateLength outgoing =
      -(coordinateLength incoming * coordinateLength outgoing) / 4 by
        rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        ring1).trans_le nonopposing
  have identity : incoming.re * (normalized incoming + normalized outgoing).re +
      incoming.im * (normalized incoming + normalized outgoing).im =
      Gaussian.Norm.Basic.normSq incoming / coordinateLength incoming +
        (incoming.re * outgoing.re + incoming.im * outgoing.im) / coordinateLength outgoing := by
    simp only [-eq_self, -iff_self, normalized_read, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Norm.Basic.normSq, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  exact (half_sub_quarter (coordinateLength incoming)).symm.trans_le
    ((Arithmetic.add_le_add_direct selfBound mixedBound).trans_eq identity.symm)

public section

variable (first middle last : Canonical)
  (incomingNonzero : middle - first ≠ 0) (outgoingNonzero : last - middle ≠ 0)
  (nonopposing : -((Fraction.abs (middle - first).re + Fraction.abs (middle - first).im) *
      (Fraction.abs (last - middle).re + Fraction.abs (last - middle).im)) / 4 ≤
    (middle - first).re * (last - middle).re + (middle - first).im * (last - middle).im)

/-- Balance the two original incident displacements by their coordinate absolute sums.

Each displacement is nonzero. Their dot product may be negative by at
most one quarter of the product of those sums; the resulting direction
still projects onto each incident edge by at least one quarter of its sum.
-/
def balanced : ForwardDirection first middle last := by
  let incoming := middle - first
  let outgoing := last - middle
  let direction := normalized incoming + normalized outgoing
  have firstBound := incoming_bound incoming outgoing incomingNonzero outgoingNonzero nonopposing
  have reversed : -(coordinateLength outgoing * coordinateLength incoming) / 4 ≤
      outgoing.re * incoming.re + outgoing.im * incoming.im :=
    (congrArg (fun value : Fraction.Rational => -value / 4)
      (Fraction.Field.mul_comm (coordinateLength outgoing) (coordinateLength incoming))).trans_le
        (nonopposing.trans_eq (by dsimp only [incoming, outgoing]; ring1))
  have lastBound := incoming_bound outgoing incoming outgoingNonzero incomingNonzero reversed
  have same : normalized outgoing + normalized incoming = direction := Gaussian.Basic.add_comm _ _
  have lastReading := congrArg (fun value : Canonical => outgoing.re * value.re + outgoing.im * value.im) same
  refine ⟨direction, ?_, ?_⟩
  · exact (Field.div_pos_direct (coordinateLength_positive incoming incomingNonzero) (by decide)).trans_le
      firstBound
  · exact (Field.div_pos_direct (coordinateLength_positive outgoing outgoingNonzero) (by decide)).trans_le
      (lastBound.trans_eq lastReading)

/-- The balanced direction reads the exact original normalized incident coordinates. -/
theorem balanced_read : (balanced first middle last incomingNonzero outgoingNonzero nonopposing).val =
    ⟨(middle - first).re / (Fraction.abs (middle - first).re + Fraction.abs (middle - first).im) +
        (last - middle).re / (Fraction.abs (last - middle).re + Fraction.abs (last - middle).im),
      (middle - first).im / (Fraction.abs (middle - first).re + Fraction.abs (middle - first).im) +
        (last - middle).im / (Fraction.abs (last - middle).re + Fraction.abs (last - middle).im)⟩ := by
  change normalized (middle - first) + normalized (last - middle) = _
  rewrite [normalized_read, normalized_read]
  apply Gaussian.Basic.ext <;> rfl

/-- The original incoming projection is at least one quarter of its coordinate absolute sum. -/
theorem balanced_incoming :
    (Fraction.abs (middle - first).re + Fraction.abs (middle - first).im) / 4 ≤
      (middle - first).re * (balanced first middle last incomingNonzero outgoingNonzero nonopposing).val.re +
        (middle - first).im * (balanced first middle last incomingNonzero outgoingNonzero nonopposing).val.im :=
  incoming_bound (middle - first) (last - middle) incomingNonzero outgoingNonzero nonopposing

/-- The original outgoing projection is at least one quarter of its coordinate absolute sum. -/
theorem balanced_outgoing :
    (Fraction.abs (last - middle).re + Fraction.abs (last - middle).im) / 4 ≤
      (last - middle).re * (balanced first middle last incomingNonzero outgoingNonzero nonopposing).val.re +
        (last - middle).im * (balanced first middle last incomingNonzero outgoingNonzero nonopposing).val.im := by
  have reversed : -(coordinateLength (last - middle) * coordinateLength (middle - first)) / 4 ≤
      (last - middle).re * (middle - first).re + (last - middle).im * (middle - first).im :=
    (congrArg (fun value : Fraction.Rational => -value / 4)
      (Fraction.Field.mul_comm (coordinateLength (last - middle)) (coordinateLength (middle - first)))).trans_le
        (nonopposing.trans_eq (by ring1))
  have bound := incoming_bound (last - middle) (middle - first) outgoingNonzero incomingNonzero reversed
  have same : normalized (last - middle) + normalized (middle - first) =
      (balanced first middle last incomingNonzero outgoingNonzero nonopposing).val := Gaussian.Basic.add_comm _ _
  exact bound.trans_eq (congrArg
    (fun value : Canonical => (last - middle).re * value.re + (last - middle).im * value.im) same)

/-- The balanced direction has squared norm at most four, independently of both original lengths. -/
theorem balanced_normSq_le :
    Gaussian.Norm.Basic.normSq (balanced first middle last incomingNonzero outgoingNonzero nonopposing).val ≤ 4 := by
  have bound := Gaussian.Norm.Bounds.normSq_add_le_two (normalized (middle - first)) (normalized (last - middle))
  have normalizedBounds := Arithmetic.add_le_add_direct
    (normalized_normSq_le_one (middle - first) incomingNonzero)
    (normalized_normSq_le_one (last - middle) outgoingNonzero)
  exact bound.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct normalizedBounds
    (by decide : (0 : Fraction.Rational) ≤ 2)).trans_eq (by ring1))

end

end Purelib.Geometry.Rational.Affine.Segment.ForwardDirection
