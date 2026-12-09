module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.Side
public import Purelib.Curves.Superelliptic.Charts.Linear.FaceCone.ChartPath
import Purelib.Geometry.Rational.Box.Square.Reciprocal.RimContact
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Contacts
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Affine.ReciprocalRadial
import Purelib.Geometry.Rational.Box.Square.Symmetric.Norm
import Purelib.Polynomial.Dense.Gaussian.Basic

/-!
# Exact native contacts of two original nonzero reciprocal face readings

The two supplied face locations keep their retained clocks. Their actual
exterior rim readings identify the original shared directed side, including
the last-to-first wrap, and give its exact native radial clocks.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanLocation

open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {saved : LinearCharts curve degree} {point : Canonical}

/-- Read the original exterior rim point of a supplied genuine nonzero reciprocal location.

The same outer clock scales its inverse coordinate onto the original side
at the reversed saved inner clock. This uses the supplied location and
never runs an exterior selector again.
-/
def exterior (saved : LinearCharts curve degree) (location : saved.FanLocation point) (nonzero : point ≠ 0) :
    ExteriorSelection saved.radius point⁻¹ := by
  let side := location.1
  let outer := location.2.val.1
  let inner := location.2.val.2
  let originalTime := reverseTime inner
  let edge := edgePoint saved.radius side originalTime.val
  have radiusPositive := saved.radius_positive
  have outerPositive : 0 < outer.val := ⟨outer.property.1, fun nonpositive =>
    let zero : UnitParameter := ⟨0, by decide, by decide⟩
    have outerZero : outer = zero :=
      Subtype.ext (Data.Rat.Fraction.Order.Basic.le_antisymm _ _ nonpositive outer.property.1)
    nonzero (location.2.property.symm.trans
      ((congrArg (fun clock => saved.fanPoint side clock inner) outerZero).trans (saved.fan_apex side inner)))⟩
  have edgeNonzero : edge ≠ 0 := fun zero =>
    (pow_pos_direct radiusPositive 2).2
      (((Symmetric.Norm.symmetric_boundary_norm_bounds radiusPositive.le
        (edgePoint_onBoundary radiusPositive.le side originalTime.property)).1).trans_eq
        ((congrArg Gaussian.Norm.Basic.normSq zero).trans Gaussian.Norm.Basic.normSq_zero))
  have sourceRead : Affine.ReciprocalRadial.source (corner saved.radius (Box.Square.edge side).finish)
      (corner saved.radius (Box.Square.edge side).start) inner.val = edge :=
    (Affine.ReciprocalRadial.source_eq_line _ _ _).trans (Affine.line_reverse _ _ _)
  have original : point = scale outer.val edge⁻¹ := location.2.property.symm.trans
    (congrArg (fun source : Canonical => scale outer.val source⁻¹) sourceRead)
  have scaled : edge = scale outer.val point⁻¹ := by
    apply Gaussian.Field.mul_right_cancel_of_ne nonzero
    calc
      edge * point = edge * scale outer.val edge⁻¹ := congrArg (edge * ·) original
      _ = scale outer.val (edge * edge⁻¹) := Gaussian.Scale.mul_scale _ _ _
      _ = scale outer.val (point⁻¹ * point) := congrArg (scale outer.val)
        ((Canonical.mul_inv_cancel edge edgeNonzero).trans (Canonical.inv_mul_cancel point nonzero).symm)
      _ = scale outer.val point⁻¹ * point := Gaussian.Scale.scale_mul_product _ _ _
  exact ⟨side, ⟨(outer.val, originalTime.val), outerPositive, outer.property.2,
    originalTime.property.1, originalTime.property.2, scaled⟩⟩

/-- Recover an original local clock from its exact reversed parameter. -/
private theorem clock_of_reverse_eq (clock other : UnitParameter) (same : (reverseTime clock).val = other.val) :
    clock = reverseTime other :=
  (reverseTime_reverseTime clock).symm.trans (congrArg reverseTime (Subtype.ext same))

/-- Two original nonzero readings of the same point and side retain exactly the same native clocks. -/
theorem sameSide_clocks (saved : LinearCharts curve degree) (first last : saved.FanLocation point)
    (nonzero : point ≠ 0) (same : first.1 = last.1) : first.2.val = last.2.val := by
  let left := exterior saved first nonzero
  let right := exterior saved last nonzero
  have outer := Subtype.ext (left.radial_eq saved.radius_positive right)
  have edge : (reverseTime first.2.val.2).val = (reverseTime last.2.val.2).val :=
    left.sameSide_parameter saved.radius_positive right same
  have inner := (clock_of_reverse_eq _ (reverseTime last.2.val.2) edge).trans
    (reverseTime_reverseTime last.2.val.2)
  exact Prod.ext outer inner

/-- Both original occurrences and clocks of a shared directed native contact. -/
abbrev SignedContact (first last : saved.FanLocation point) :=
  (contact : ChartPath.Contact) × {reversed : Bool //
    (Sphere.pairOccurrence contact.1 reversed).1 = Sphere.infinityIndex first.1 ∧
    (Sphere.pairOccurrence contact.1 (!reversed)).1 = Sphere.infinityIndex last.1 ∧
    pairClocks contact.1 reversed contact.2 = first.2.val ∧
    pairClocks contact.1 (!reversed) contact.2 = last.2.val}

/-- Read the exact original signed contact from two different fan sectors at a shared nonzero point.

The returned radial time is the supplied first location's cached outer
clock. The forward and reverse branches keep the original ordered mate,
with unchanged native clocks on both sides of the contact.
-/
def contact (saved : LinearCharts curve degree) (first last : saved.FanLocation point)
    (nonzero : point ≠ 0) (different : first.1 ≠ last.1) : SignedContact first last := by
  let left := exterior saved first nonzero
  let right := exterior saved last nonzero
  let zero : UnitParameter := ⟨0, by decide, by decide⟩
  let one : UnitParameter := ⟨1, by decide, by decide⟩
  have reverseZero : reverseTime zero = one := Subtype.ext (by decide)
  have reverseOne : reverseTime one = zero := Subtype.ext (by decide)
  have radial : first.2.val.1 = last.2.val.1 := Subtype.ext (left.radial_eq saved.radius_positive right)
  by_cases following : cyclicSuccessor (by decide) first.1 = last.1
  · have clocks := left.successor_parameters saved.radius_positive right following
    have finish : first.2.val.2 = zero := (clock_of_reverse_eq _ one clocks.1).trans reverseOne
    have start : last.2.val.2 = one := (clock_of_reverse_eq _ zero clocks.2).trans reverseZero
    exact ⟨⟨.inr (.inl first.1), first.2.val.1⟩, ⟨false, rfl, congrArg Sphere.infinityIndex following,
      Prod.ext rfl finish.symm, Prod.ext radial start.symm⟩⟩
  · have preceding : cyclicSuccessor (by decide) last.1 = first.1 := by
      rcases left.contact saved.radius_positive right with same | next | previous
      · exact (different same.1).elim
      · exact (following next.1).elim
      · exact previous.1
    have clocks := right.successor_parameters saved.radius_positive left preceding
    have start : first.2.val.2 = one := (clock_of_reverse_eq _ zero clocks.2).trans reverseZero
    have finish : last.2.val.2 = zero := (clock_of_reverse_eq _ one clocks.1).trans reverseOne
    exact ⟨⟨.inr (.inl last.1), first.2.val.1⟩, ⟨true, congrArg Sphere.infinityIndex preceding, rfl,
      Prod.ext rfl start.symm, Prod.ext radial finish.symm⟩⟩

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanLocation
