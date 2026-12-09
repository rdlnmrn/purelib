module

public import Purelib.Geometry.Rational.Polygon.Collar.Strip.Parameters
public import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

/-! Outer-only subdivisions of the original first strip triangle keep the
same inner source corner. The second original triangle, its diagonal and
its complete inner side remain unchanged. -/

namespace Purelib.Geometry.Rational.Polygon.Collar

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Affine

/-- Read one positive subtriangle of the original strip's outer side.

The original ordered vertices are (right,1), (left,1), (0,0).
Only the outer side is subdivided; the original inner source corner is
retained. The result is the same original boundary time and unit fibre.
-/
@[expose] public def outerTriangleParameters
    (left right outer inner : Fraction.Rational) : Fraction.Rational × Fraction.Rational :=
  (right + outer * (left * (1 - inner) - right), 1 - outer * inner)

/-- The outer subdivision is the original affine triangle on its three exact parameter vertices. -/
public theorem outerTriangleParameters_point (left right outer inner : Fraction.Rational) :
    (⟨(outerTriangleParameters left right outer inner).1,
      (outerTriangleParameters left right outer inner).2⟩ : Canonical) =
      Triangle.point (⟨right, 1⟩ : Canonical) ⟨left, 1⟩ ⟨0, 0⟩ outer inner := by
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, outerTriangleParameters, Triangle.point, line,
      Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Cast.ofCoordinate_re,
      Gaussian.Cast.ofCoordinate_im] <;> ring1

/-- A strictly increasing outer interval gives a strictly positive original parameter triangle. -/
public theorem outerTriangleParameters_positive {left right : Fraction.Rational}
    (ordered : left < right) :
    0 < Triangle.determinant (⟨right, 1⟩ : Canonical) ⟨left, 1⟩ ⟨0, 0⟩ := by
  have reading : Triangle.determinant (⟨right, 1⟩ : Canonical) ⟨left, 1⟩ ⟨0, 0⟩ = right - left := by
    unfold Triangle.determinant
    ring1
  exact (Arithmetic.sub_pos_direct ordered).trans_eq reading.symm

/-- Every unit reading of an original outer subtriangle stays in the same unit strip. -/
public theorem outerTriangleParameters_unit {left right outer inner : Fraction.Rational}
    (leftUnit : 0 ≤ left ∧ left ≤ 1) (rightUnit : 0 ≤ right ∧ right ≤ 1)
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) :
    (0 ≤ (outerTriangleParameters left right outer inner).1 ∧
      (outerTriangleParameters left right outer inner).1 ≤ 1) ∧
    (0 ≤ (outerTriangleParameters left right outer inner).2 ∧
      (outerTriangleParameters left right outer inner).2 ≤ 1) := by
  have zeroUnit : (0 : Fraction.Rational) ≤ 0 ∧ (0 : Fraction.Rational) ≤ 1 :=
    ⟨Basic.le_refl _, by decide⟩
  have oneUnit : (0 : Fraction.Rational) ≤ 1 ∧ (1 : Fraction.Rational) ≤ 1 :=
    ⟨by decide, Basic.le_refl _⟩
  have timeBounds := Box.coordinate_between rightUnit
    (Box.coordinate_between leftUnit zeroUnit innerUnit) outerUnit
  have fibreBounds := Box.coordinate_between oneUnit
    (Box.coordinate_between oneUnit zeroUnit innerUnit) outerUnit
  have timeRead : right + outer * (left + inner * (0 - left) - right) =
      (outerTriangleParameters left right outer inner).1 := by
    unfold outerTriangleParameters
    ring1
  have fibreRead : 1 + outer * (1 + inner * (0 - 1) - 1) =
      (outerTriangleParameters left right outer inner).2 := by
    unfold outerTriangleParameters
    ring1
  exact ⟨⟨timeBounds.1.trans_eq timeRead, timeRead.symm.trans_le timeBounds.2⟩,
    ⟨fibreBounds.1.trans_eq fibreRead, fibreRead.symm.trans_le fibreBounds.2⟩⟩

/-- The unsubdivided outer interval retains exactly the original first strip parameters. -/
public theorem outerTriangleParameters_original (outer inner : Fraction.Rational) :
    outerTriangleParameters 0 1 outer inner = stripParameters 0 outer inner := by
  change (1 + outer * (0 * (1 - inner) - 1), 1 - outer * inner) =
    (1 - outer, 1 - outer * inner)
  exact Prod.ext (by ring1) rfl

/-- The directed outer side traverses its same original interval from right to left at fibre one. -/
public theorem outerTriangleParameters_outer (left right time : Fraction.Rational) :
    outerTriangleParameters left right time 0 = (right + (left - right) * time, 1) := by
  unfold outerTriangleParameters
  apply Prod.ext <;> ring1

/-- The closing radial side retains its right endpoint and the original inner source corner. -/
public theorem outerTriangleParameters_right (left right time : Fraction.Rational) :
    outerTriangleParameters left right (1 - time) 1 = (right * time, time) := by
  unfold outerTriangleParameters
  apply Prod.ext <;> ring1

/-- The middle radial side retains its left endpoint and that same original inner source corner. -/
public theorem outerTriangleParameters_left (left right time : Fraction.Rational) :
    outerTriangleParameters left right 1 time = (left * (1 - time), 1 - time) := by
  unfold outerTriangleParameters
  apply Prod.ext <;> ring1

/-- Consecutive outer triangles have identical coefficients on their oppositely directed radial sides. -/
public theorem outerTriangleParameters_seam (left middle right time : Fraction.Rational) :
    outerTriangleParameters left middle (1 - time) 1 =
      outerTriangleParameters middle right 1 (1 - time) :=
  (outerTriangleParameters_right left middle time).trans
    ((Prod.ext (by ring1) (by ring1)).trans
      (outerTriangleParameters_left middle right (1 - time)).symm)

/-- The final outer triangle keeps the exact original diagonal against the unchanged second triangle. -/
public theorem outerTriangleParameters_diagonal (left outer : Fraction.Rational) :
    outerTriangleParameters left 1 outer 1 = stripParameters 1 outer 0 := by
  change (1 + outer * (left * (1 - 1) - 1), 1 - outer * 1) =
    (1 - outer + outer * 0, 1 - outer)
  apply Prod.ext <;> ring1

/-- The first outer triangle keeps the exact original source radial side. -/
public theorem outerTriangleParameters_source (right time : Fraction.Rational) :
    outerTriangleParameters 0 right 1 time = stripParameters 0 1 time := by
  change (right + 1 * (0 * (1 - time) - right), 1 - 1 * time) =
    (1 - 1, 1 - 1 * time)
  exact Prod.ext (by ring1) rfl

/-- Both outer subtriangle sides meet at the same original inner source corner. -/
public theorem outerTriangleParameters_anchor (left right : Fraction.Rational) :
    outerTriangleParameters left right 1 1 = (0, 0) := by
  unfold outerTriangleParameters
  apply Prod.ext <;> ring1

/-- Every filled outer subtriangle stays between its two exact radial lines.

The inequalities retain the original unit fibre without dividing by it,
so the common inner anchor remains included when the fibre is zero.
-/
public theorem outerTriangleParameters_sector {left right outer inner : Fraction.Rational}
    (ordered : left ≤ right) (outerUnit : 0 ≤ outer ∧ outer ≤ 1)
    (innerUnit : 0 ≤ inner ∧ inner ≤ 1) :
    left * (outerTriangleParameters left right outer inner).2 ≤
      (outerTriangleParameters left right outer inner).1 ∧
    (outerTriangleParameters left right outer inner).1 ≤
      right * (outerTriangleParameters left right outer inner).2 := by
  have gap := Arithmetic.sub_nonneg_direct ordered
  have firstPayment := Arithmetic.mul_nonneg_direct
    (Arithmetic.sub_nonneg_direct outerUnit.2) gap
  have lastPayment := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct outerUnit.1 (Arithmetic.sub_nonneg_direct innerUnit.2)) gap
  have firstRead : (outerTriangleParameters left right outer inner).1 -
      left * (outerTriangleParameters left right outer inner).2 = (1 - outer) * (right - left) := by
    unfold outerTriangleParameters
    ring1
  have lastRead : right * (outerTriangleParameters left right outer inner).2 -
      (outerTriangleParameters left right outer inner).1 = outer * (1 - inner) * (right - left) := by
    unfold outerTriangleParameters
    ring1
  exact ⟨Arithmetic.le_of_sub_nonneg_direct (firstPayment.trans_eq firstRead.symm),
    Arithmetic.le_of_sub_nonneg_direct (lastPayment.trans_eq lastRead.symm)⟩

/-- A common point of consecutive outer triangles lies on their identical retained radial side. -/
public theorem outerTriangleParameters_seam_of_meeting
    {left middle right firstOuter firstInner lastOuter lastInner : Fraction.Rational}
    (firstOrder : left ≤ middle) (lastOrder : middle ≤ right)
    (firstOuterUnit : 0 ≤ firstOuter ∧ firstOuter ≤ 1)
    (firstInnerUnit : 0 ≤ firstInner ∧ firstInner ≤ 1)
    (lastOuterUnit : 0 ≤ lastOuter ∧ lastOuter ≤ 1)
    (lastInnerUnit : 0 ≤ lastInner ∧ lastInner ≤ 1)
    (same : outerTriangleParameters left middle firstOuter firstInner =
      outerTriangleParameters middle right lastOuter lastInner) :
    (outerTriangleParameters left middle firstOuter firstInner).1 =
      middle * (outerTriangleParameters left middle firstOuter firstInner).2 := by
  have firstBound := (outerTriangleParameters_sector firstOrder firstOuterUnit firstInnerUnit).2
  have lastBound := (outerTriangleParameters_sector lastOrder lastOuterUnit lastInnerUnit).1
  have timeRead := congrArg Prod.fst same
  have fibreRead := congrArg Prod.snd same
  exact Basic.le_antisymm _ _ firstBound
    (((congrArg (fun fibre : Fraction.Rational => middle * fibre) fibreRead).trans_le lastBound).trans_eq
      timeRead.symm)

end Purelib.Geometry.Rational.Polygon.Collar
