module

public import Purelib.Geometry.Rational.Affine.Triangle
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Rational.Affine.Triangle.Bounds
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

/-! Signed determinant margins transport through the same paid query
 displacement. One or two original edges use their retained common
 quadrance bound, without selecting samples or constructing comparisons. -/

public section

namespace Purelib.Geometry.Rational.Affine.Triangle

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- A paid displacement preserves one positive determinant margin in its original frame.

A nonnegative margin, one positive common quadrance bound and an actual
squared-distance payment transfer the original strict signed reading.
The edge and both query points remain the supplied values.
-/
theorem determinant_margin_of_close (origin target query reference : Canonical)
    {margin bound : Fraction.Rational} (marginNonnegative : 0 ≤ margin) (boundPositive : 0 < bound)
    (edgeBound : Norm.Basic.normSq (target - origin) ≤ bound)
    (close : Norm.Basic.normSq (query - reference) < margin ^ 2 / bound)
    (leading : 2 * margin < determinant origin target reference) :
    margin < determinant origin target query := by
  have paid : Norm.Basic.normSq (target - origin) *
      Norm.Basic.normSq (query - reference) < margin ^ 2 := by
    calc
      Norm.Basic.normSq (target - origin) * Norm.Basic.normSq (query - reference) ≤
          bound * Norm.Basic.normSq (query - reference) :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct edgeBound (Norm.Basic.normSq_nonneg _)
      _ < bound * (margin ^ 2 / bound) := Arithmetic.mul_lt_mul_of_pos_left_direct boundPositive close
      _ = (margin ^ 2 / bound) * bound := Fraction.Field.mul_comm _ _
      _ = margin ^ 2 := Fraction.Field.div_mul_cancel_of_ne _ _ boundPositive.ne'
  have lower := (determinant_between_of_normSq_sub_lt origin target query reference
    marginNonnegative paid).1
  have remaining : margin < determinant origin target reference - margin :=
    (show margin = 2 * margin - margin by ring1).trans_lt
      (Arithmetic.sub_lt_sub_right_direct leading margin)
  exact remaining.trans lower

/-- One paid query displacement preserves two original determinant margins.

Both edges share the same supplied origin, query, reference and positive
quadrance bound. The two scalar conclusions consume that identical
payment and retain the original independent edge bounds.
-/
theorem determinant_margins_of_close (origin firstTarget lastTarget query reference : Canonical)
    {margin bound : Fraction.Rational} (marginNonnegative : 0 ≤ margin) (boundPositive : 0 < bound)
    (firstBound : Norm.Basic.normSq (firstTarget - origin) ≤ bound)
    (lastBound : Norm.Basic.normSq (lastTarget - origin) ≤ bound)
    (close : Norm.Basic.normSq (query - reference) < margin ^ 2 / bound)
    (firstLeading : 2 * margin < determinant origin firstTarget reference)
    (lastLeading : 2 * margin < determinant origin lastTarget reference) :
    margin < determinant origin firstTarget query ∧ margin < determinant origin lastTarget query :=
  ⟨determinant_margin_of_close origin firstTarget query reference marginNonnegative boundPositive
    firstBound close firstLeading,
   determinant_margin_of_close origin lastTarget query reference marginNonnegative boundPositive
    lastBound close lastLeading⟩

/-- The same one-sided payment leaves two full comparison-error margins below a scaled side. -/
private theorem two_margin_lt {margin payment determinant scale : Fraction.Rational}
    (marginNonnegative : 0 ≤ margin) (scalePositive : 0 < scale) (scaleBound : 2 * scale ≤ 160)
    (paid : 160 * margin ≤ payment) (side : payment < scale * determinant) :
    2 * margin < determinant := by
  have first : (2 * margin) * scale ≤ 160 * margin :=
    (show (2 * margin) * scale = (2 * scale) * margin by ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct scaleBound marginNonnegative)
  exact Arithmetic.lt_of_mul_lt_mul_right_direct
    ((first.trans paid).trans_lt (side.trans_eq (Fraction.Field.mul_comm _ _))) scalePositive

/-- Two paid outgoing secant sides survive the same original endpoint displacement.

The five points are actual scalar readings. One positive margin is paid
by the original two scaled secant determinants; the same squared-distance
certificate transports both sides to the incoming reference point.
-/
theorem outgoing_sides_of_secant (origin innerTarget query incoming outgoing : Canonical)
    {margin bound payment : Fraction.Rational}
    (marginPositive : 0 < margin) (boundPositive : 0 < bound)
    (paid : 160 * margin ≤ payment)
    (innerBound : Norm.Basic.normSq (innerTarget - origin) ≤ bound)
    (outerBound : Norm.Basic.normSq (query - origin) ≤ bound)
    (close : Norm.Basic.normSq (incoming - outgoing) < margin ^ 2 / bound)
    (innerSide : payment < 80 * determinant origin innerTarget outgoing)
    (outerSide : payment < 16 * determinant origin query outgoing) :
    margin < determinant origin innerTarget incoming ∧ margin < determinant origin query incoming := by
  have innerLeading : 2 * margin < determinant origin innerTarget outgoing :=
    two_margin_lt marginPositive.le (Fraction.Cast.Order.natCast_pos_direct (n := 80) (by decide))
      (show (2 : Fraction.Rational) * 80 ≤ 160 by
        exact (show (2 : Fraction.Rational) * 80 = 160 by ring1).trans_le (Basic.le_refl _)) paid innerSide
  have outerLeading : 2 * margin < determinant origin query outgoing :=
    two_margin_lt marginPositive.le (Fraction.Cast.Order.natCast_pos_direct (n := 16) (by decide))
      ((show (2 : Fraction.Rational) * 16 = 32 by ring1).trans_le
        (Fraction.Cast.Order.natCast_le_direct (m := 32) (n := 160) (by decide))) paid outerSide
  exact determinant_margins_of_close origin innerTarget query incoming outgoing
    marginPositive.le boundPositive innerBound outerBound close innerLeading outerLeading

/-- Two paid incoming secant sides survive the reversed original endpoint displacement.

The incoming point remains the reference in the original scaled secant
readings. Symmetry of that identical squared-distance certificate and
cyclic determinant identities transport the sides to the outgoing point.
-/
theorem incoming_sides_of_secant (inner join query incoming outgoing : Canonical)
    {margin bound payment : Fraction.Rational}
    (marginPositive : 0 < margin) (boundPositive : 0 < bound)
    (paid : 160 * margin ≤ payment)
    (innerBound : Norm.Basic.normSq (inner - join) ≤ bound)
    (outerBound : Norm.Basic.normSq (query - join) ≤ bound)
    (close : Norm.Basic.normSq (incoming - outgoing) < margin ^ 2 / bound)
    (innerSide : payment < 80 * determinant inner join incoming)
    (outerSide : payment < 16 * determinant join incoming query) :
    margin < determinant inner join outgoing ∧ margin < determinant join outgoing query := by
  have innerLeading : 2 * margin < determinant inner join incoming :=
    two_margin_lt marginPositive.le (Fraction.Cast.Order.natCast_pos_direct (n := 80) (by decide))
      (show (2 : Fraction.Rational) * 80 ≤ 160 by
        exact (show (2 : Fraction.Rational) * 80 = 160 by ring1).trans_le (Basic.le_refl _)) paid innerSide
  have outerLeading : 2 * margin < determinant query join incoming :=
    (two_margin_lt marginPositive.le (Fraction.Cast.Order.natCast_pos_direct (n := 16) (by decide))
      ((show (2 : Fraction.Rational) * 16 = 32 by ring1).trans_le
        (Fraction.Cast.Order.natCast_le_direct (m := 32) (n := 160) (by decide))) paid outerSide).trans_eq
          (determinant_rotate join incoming query).symm
  have reverseClose : Norm.Basic.normSq (outgoing - incoming) < margin ^ 2 / bound :=
    (Norm.Bounds.normSq_sub_symm outgoing incoming).trans_lt close
  have innerReverse : Norm.Basic.normSq (join - inner) ≤ bound :=
    (Norm.Bounds.normSq_sub_symm join inner).trans_le innerBound
  have outerReverse : Norm.Basic.normSq (join - query) ≤ bound :=
    (Norm.Bounds.normSq_sub_symm join query).trans_le outerBound
  have first := determinant_margin_of_close inner join outgoing incoming marginPositive.le boundPositive
    innerReverse reverseClose innerLeading
  have second := determinant_margin_of_close query join outgoing incoming marginPositive.le boundPositive
    outerReverse reverseClose outerLeading
  exact ⟨first, second.trans_eq (determinant_rotate join outgoing query)⟩

/-- Four paid adjacent secant sides retain one identical incoming reference point.

The incoming pair is read directly at the original reference. The outgoing
pair uses the same paid displacement as the one-sided outgoing operation.
Both positive payments retain their separate scalar bounds; no sample or
endpoint is replaced by an equivalent program's sample.
-/
theorem adjacent_sides_of_secants
    (inner join innerTarget query target incoming outgoing : Canonical)
    {margin bound incomingPayment outgoingPayment : Fraction.Rational}
    (marginPositive : 0 < margin) (boundPositive : 0 < bound)
    (incomingPaid : 160 * margin ≤ incomingPayment) (outgoingPaid : 160 * margin ≤ outgoingPayment)
    (innerBound : Norm.Basic.normSq (innerTarget - join) ≤ bound)
    (outerBound : Norm.Basic.normSq (target - join) ≤ bound)
    (close : Norm.Basic.normSq (incoming - outgoing) < margin ^ 2 / bound)
    (incomingInner : incomingPayment < 80 * determinant inner join incoming)
    (incomingOuter : incomingPayment < 16 * determinant join incoming query)
    (outgoingInner : outgoingPayment < 80 * determinant join innerTarget outgoing)
    (outgoingOuter : outgoingPayment < 16 * determinant join target outgoing) :
    margin < determinant inner join incoming ∧ margin < determinant join incoming query ∧
      margin < determinant join innerTarget incoming ∧ margin < determinant join target incoming := by
  have innerLeading : 2 * margin < determinant inner join incoming :=
    two_margin_lt marginPositive.le (Fraction.Cast.Order.natCast_pos_direct (n := 80) (by decide))
      (show (2 : Fraction.Rational) * 80 ≤ 160 by
        exact (show (2 : Fraction.Rational) * 80 = 160 by ring1).trans_le (Basic.le_refl _))
      incomingPaid incomingInner
  have outerLeading : 2 * margin < determinant join incoming query :=
    two_margin_lt marginPositive.le (Fraction.Cast.Order.natCast_pos_direct (n := 16) (by decide))
      ((show (2 : Fraction.Rational) * 16 = 32 by ring1).trans_le
        (Fraction.Cast.Order.natCast_le_direct (m := 32) (n := 160) (by decide))) incomingPaid incomingOuter
  have twice : margin < 2 * margin :=
    (show margin = 1 * margin by ring1).trans_lt
      (Arithmetic.mul_lt_mul_of_pos_right_direct (show (1 : Fraction.Rational) < 2 by decide) marginPositive)
  have outgoing := outgoing_sides_of_secant join innerTarget target incoming outgoing
    marginPositive boundPositive outgoingPaid innerBound outerBound close outgoingInner outgoingOuter
  exact ⟨twice.trans innerLeading, twice.trans outerLeading, outgoing.1, outgoing.2⟩

end Purelib.Geometry.Rational.Affine.Triangle
