module

public import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Parameters of the original two strip triangles

The rectangle corners (1,1), (0,1), (0,0), (1,0) determine two
original nested affine triangles. Their coefficient readings preserve
all six ordered sides, the shared diagonal and the unit square.
The total locator returns one original triangle with exact unit parameters.
-/

namespace Purelib.Geometry.Rational.Polygon.Collar

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Affine

/-- Read the boundary time and outward fibre coefficient on one of the two original strip triangles.

The ordered rectangle corners are (1,1), (0,1), (0,0), (1,0).
The first triangle uses the first three corners; the second uses the
first, third and fourth. The two displayed triangle parameters are the
original nested unit affine parameters, not barycentric coordinates.
-/
@[expose] public def stripParameters (face : Fin 2) (outer inner : Fraction.Rational) :
    Fraction.Rational × Fraction.Rational :=
  if face.val = 0 then (1 - outer, 1 - outer * inner)
  else (1 - outer + outer * inner, 1 - outer)

/-- The first strip coefficient pair is exactly its original rectangle triangle reading. -/
public theorem stripParameters_first_point (outer inner : Fraction.Rational) :
    (⟨(stripParameters 0 outer inner).1, (stripParameters 0 outer inner).2⟩ : Canonical) =
      Triangle.point (⟨1, 1⟩ : Canonical) ⟨0, 1⟩ ⟨0, 0⟩ outer inner := by
  apply Gaussian.Basic.ext
  · change 1 - outer = _
    simp only [-eq_self, -iff_self, Triangle.point, line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
    ring1
  · change 1 - outer * inner = _
    simp only [-eq_self, -iff_self, Triangle.point, line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
    ring1

/-- The second strip coefficient pair is exactly the other original rectangle triangle reading. -/
public theorem stripParameters_second_point (outer inner : Fraction.Rational) :
    (⟨(stripParameters 1 outer inner).1, (stripParameters 1 outer inner).2⟩ : Canonical) =
      Triangle.point (⟨1, 1⟩ : Canonical) ⟨0, 0⟩ ⟨1, 0⟩ outer inner := by
  apply Gaussian.Basic.ext
  · change 1 - outer + outer * inner = _
    simp only [-eq_self, -iff_self, Triangle.point, line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
    ring1
  · change 1 - outer = _
    simp only [-eq_self, -iff_self, Triangle.point, line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
    ring1

/-- Both strip coefficients remain unit on either original closed parameter triangle. -/
public theorem stripParameters_unit (face : Fin 2) {outer inner : Fraction.Rational}
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) :
    (0 ≤ (stripParameters face outer inner).1 ∧ (stripParameters face outer inner).1 ≤ 1) ∧
      (0 ≤ (stripParameters face outer inner).2 ∧ (stripParameters face outer inner).2 ≤ 1) := by
  have complement : 0 ≤ 1 - outer ∧ 1 - outer ≤ 1 :=
    ⟨Arithmetic.sub_nonneg_direct outerUnit.2,
      (Arithmetic.sub_le_sub_left_direct outerUnit.1 1).trans_eq (by ring1)⟩
  have productNonnegative : 0 ≤ outer * inner := Arithmetic.mul_nonneg_direct outerUnit.1 innerUnit.1
  have productBound : outer * inner ≤ outer :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct innerUnit.2 outerUnit.1).trans_eq
      (Fraction.Field.mul_one_direct outer)
  have firstFibre : 0 ≤ 1 - outer * inner ∧ 1 - outer * inner ≤ 1 :=
    ⟨Arithmetic.sub_nonneg_direct (productBound.trans outerUnit.2),
      (Arithmetic.sub_le_sub_left_direct productNonnegative 1).trans_eq (by ring1)⟩
  have secondTime : 0 ≤ 1 - outer + outer * inner ∧ 1 - outer + outer * inner ≤ 1 :=
    ⟨(show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct complement.1 productNonnegative),
      (Arithmetic.add_le_add_direct (Basic.le_refl (1 - outer)) productBound).trans_eq (by ring1)⟩
  let property (parameters : Fraction.Rational × Fraction.Rational) : Prop :=
    (0 ≤ parameters.1 ∧ parameters.1 ≤ 1) ∧ (0 ≤ parameters.2 ∧ parameters.2 ≤ 1)
  by_cases first : face.val = 0
  · have reading : stripParameters face outer inner = (1 - outer, 1 - outer * inner) := by
      change (if face.val = 0 then (1 - outer, 1 - outer * inner)
        else (1 - outer + outer * inner, 1 - outer)) = _
      exact ite_eq_left first
    exact Eq.mpr (congrArg property reading) ⟨complement, firstFibre⟩
  · have reading : stripParameters face outer inner = (1 - outer + outer * inner, 1 - outer) := by
      change (if face.val = 0 then (1 - outer, 1 - outer * inner)
        else (1 - outer + outer * inner, 1 - outer)) = _
      exact ite_eq_right first
    exact Eq.mpr (congrArg property reading) ⟨secondTime, complement⟩

/-- The two original parameter triangles lie on their respective weak sides of the common diagonal. -/
public theorem stripParameters_order {outer inner : Fraction.Rational}
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) :
    (stripParameters 0 outer inner).1 ≤ (stripParameters 0 outer inner).2 ∧
      (stripParameters 1 outer inner).2 ≤ (stripParameters 1 outer inner).1 := by
  have productNonnegative := Arithmetic.mul_nonneg_direct outerUnit.1 innerUnit.1
  have productBound : outer * inner ≤ outer :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct innerUnit.2 outerUnit.1).trans_eq
      (Fraction.Field.mul_one_direct outer)
  constructor
  · change 1 - outer ≤ 1 - outer * inner
    exact Arithmetic.sub_le_sub_left_direct productBound 1
  · change 1 - outer ≤ 1 - outer + outer * inner
    exact (show 1 - outer = (1 - outer) + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) productNonnegative)

/-- A point common to the two original closed parameter triangles lies on their same diagonal. -/
public theorem stripParameters_diagonal_of_meeting
    {firstOuter firstInner lastOuter lastInner : Fraction.Rational}
    (firstOuterUnit : 0 ≤ firstOuter ∧ firstOuter ≤ 1)
    (firstInnerUnit : 0 ≤ firstInner ∧ firstInner ≤ 1)
    (lastOuterUnit : 0 ≤ lastOuter ∧ lastOuter ≤ 1)
    (lastInnerUnit : 0 ≤ lastInner ∧ lastInner ≤ 1)
    (same : stripParameters 0 firstOuter firstInner = stripParameters 1 lastOuter lastInner) :
    (stripParameters 0 firstOuter firstInner).1 = (stripParameters 0 firstOuter firstInner).2 := by
  have firstOrder := (stripParameters_order firstOuterUnit firstInnerUnit).1
  have lastOrder := (stripParameters_order lastOuterUnit lastInnerUnit).2
  have firstRead := congrArg Prod.fst same
  have lastRead := congrArg Prod.snd same
  exact Basic.le_antisymm _ _ firstOrder ((lastRead.trans_le lastOrder).trans_eq firstRead.symm)

/-- The first triangle's outer side reverses the original boundary time and has fibre one. -/
public theorem stripParameters_outer (time : Fraction.Rational) :
    stripParameters 0 time 0 = (1 - time, 1) := by
  change (1 - time, 1 - time * 0) = _
  apply Prod.ext <;> ring1

/-- The first triangle's source radial side has boundary time zero. -/
public theorem stripParameters_source (time : Fraction.Rational) :
    stripParameters 0 1 time = (0, 1 - time) := by
  change (1 - 1, 1 - 1 * time) = _
  apply Prod.ext <;> ring1

/-- The first triangle's closing side follows the shared diagonal in its original orientation. -/
public theorem stripParameters_first_diagonal (time : Fraction.Rational) :
    stripParameters 0 (1 - time) 1 = (time, time) := by
  change (1 - (1 - time), 1 - (1 - time) * 1) = _
  apply Prod.ext <;> ring1

/-- The second triangle's first side reverses that same diagonal. -/
public theorem stripParameters_second_diagonal (time : Fraction.Rational) :
    stripParameters 1 time 0 = (1 - time, 1 - time) := by
  change (1 - time + time * 0, 1 - time) = _
  apply Prod.ext <;> ring1

/-- The second triangle's inner side follows the original boundary time and has fibre zero. -/
public theorem stripParameters_inner (time : Fraction.Rational) :
    stripParameters 1 1 time = (time, 0) := by
  change (1 - 1 + 1 * time, 1 - 1) = _
  apply Prod.ext <;> ring1

/-- The second triangle's closing radial side has boundary time one. -/
public theorem stripParameters_target (time : Fraction.Rational) :
    stripParameters 1 (1 - time) 1 = (1, time) := by
  change (1 - (1 - time) + (1 - time) * 1, 1 - (1 - time)) = _
  apply Prod.ext <;> ring1

/-- The two original diagonal occurrences have the identical pair of strip coefficients. -/
public theorem stripParameters_diagonal (outer : Fraction.Rational) :
    stripParameters 0 outer 1 = stripParameters 1 outer 0 := by
  change (1 - outer, 1 - outer * 1) = (1 - outer + outer * 0, 1 - outer)
  apply Prod.ext <;> ring1

/-- Locate a unit strip point in one original triangle with exact unit parameter readbacks.

The first triangle is selected when boundary time is at most the outward
fibre. Its upper corner uses the zero outer parameter. All remaining
branches use one positive rational denominator and an explicit ratio;
no choice, square root or completed point is needed.
-/
public def locateStripParameters (time fibre : Fraction.Rational)
    (timeUnit : 0 ≤ time ∧ time ≤ 1) (fibreUnit : 0 ≤ fibre ∧ fibre ≤ 1) :
    {parameters : Fin 2 × (Fraction.Rational × Fraction.Rational) //
      (0 ≤ parameters.2.1 ∧ parameters.2.1 ≤ 1) ∧
      (0 ≤ parameters.2.2 ∧ parameters.2.2 ≤ 1) ∧
      stripParameters parameters.1 parameters.2.1 parameters.2.2 = (time, fibre)} := by
  if order : time ≤ fibre then
    if corner : time = 1 then
      have fibreOne : fibre = 1 := Basic.le_antisymm _ _ fibreUnit.2 (corner.symm.trans_le order)
      refine ⟨(0, 0, 0), ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
      change (1 - 0, 1 - 0 * 0) = (time, fibre)
      exact Prod.ext (by exact (show (1 : Fraction.Rational) - 0 = 1 by ring1).trans corner.symm)
        (by exact (show (1 : Fraction.Rational) - 0 * 0 = 1 by ring1).trans fibreOne.symm)
    else
      have before : time < 1 :=
        ⟨timeUnit.2, fun reverse => corner (Basic.le_antisymm _ _ timeUnit.2 reverse)⟩
      have denominator : 0 < 1 - time := Arithmetic.sub_pos_direct before
      let inner := (1 - fibre) / (1 - time)
      have outerUnit : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
        ⟨denominator.le,
          (Arithmetic.sub_le_sub_left_direct timeUnit.1 1).trans_eq (by ring1)⟩
      have innerUnit : 0 ≤ inner ∧ inner ≤ 1 :=
        ⟨Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct fibreUnit.2) denominator.le,
          (Field.div_le_iff_pos denominator).mpr
            ((Arithmetic.sub_le_sub_left_direct order 1).trans_eq
              (Fraction.Field.one_mul (1 - time)).symm)⟩
      have product : inner * (1 - time) = 1 - fibre :=
        Fraction.Field.div_mul_cancel_of_ne _ _ denominator.ne'
      refine ⟨(0, 1 - time, inner), outerUnit, innerUnit, ?_⟩
      change (1 - (1 - time), 1 - (1 - time) * inner) = (time, fibre)
      apply Prod.ext
      · ring1
      · exact (show 1 - (1 - time) * inner = 1 - inner * (1 - time) by ring1).trans
          ((congrArg (fun value : Fraction.Rational => 1 - value) product).trans (by ring1))
  else
    have reverse : fibre ≤ time := by
      rcases Basic.le_total time fibre with forward | backward
      · exact (order forward).elim
      · exact backward
    have before : fibre < 1 :=
      ⟨reverse.trans timeUnit.2, fun atOne => order (timeUnit.2.trans atOne)⟩
    have denominator : 0 < 1 - fibre := Arithmetic.sub_pos_direct before
    let inner := (time - fibre) / (1 - fibre)
    have outerUnit : 0 ≤ 1 - fibre ∧ 1 - fibre ≤ 1 :=
      ⟨denominator.le,
        (Arithmetic.sub_le_sub_left_direct fibreUnit.1 1).trans_eq (by ring1)⟩
    have innerUnit : 0 ≤ inner ∧ inner ≤ 1 :=
      ⟨Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct reverse) denominator.le,
        (Field.div_le_iff_pos denominator).mpr
          ((Arithmetic.sub_le_sub_right_direct timeUnit.2 fibre).trans_eq
            (Fraction.Field.one_mul (1 - fibre)).symm)⟩
    have product : inner * (1 - fibre) = time - fibre :=
      Fraction.Field.div_mul_cancel_of_ne _ _ denominator.ne'
    refine ⟨(1, 1 - fibre, inner), outerUnit, innerUnit, ?_⟩
    change (1 - (1 - fibre) + (1 - fibre) * inner, 1 - (1 - fibre)) = (time, fibre)
    apply Prod.ext
    · exact (show 1 - (1 - fibre) + (1 - fibre) * inner = fibre + inner * (1 - fibre) by ring1).trans
        ((congrArg (fun value : Fraction.Rational => fibre + value) product).trans (by ring1))
    · ring1

end Purelib.Geometry.Rational.Polygon.Collar
