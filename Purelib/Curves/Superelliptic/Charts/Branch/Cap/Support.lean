module

public import Purelib.Curves.Superelliptic.Charts.Branch.Cap
public import Purelib.Geometry.Rational.Box.Interior
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Box.Subdivision
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

/-! # The exact gap of a physical branch cap inside its named support -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {original : Neighborhoods curve} {index : Fin curve.polynomial.natDegree}

/-- A half-width physical cap lies strictly inside its named support, with a gap equal to its own half-width.

Both actual boxes remain the centered parameter squares of their supplied
caps. The smallest of the four exact side gaps uses the same retained
physical radius.
-/
public theorem strict_support_at_half (physical support : Cap original index)
    (half : physical.radius = support.radius / 2) :
    physical.box.StrictInterior support.box ∧ Box.Interior.strictBoxGap physical.box support.box = physical.radius := by
  have doubled : physical.radius + physical.radius = support.radius :=
    (show physical.radius + physical.radius = physical.radius * 2 by ring1).trans
      ((congrArg (fun width : Rational => width * 2) half).trans
        (Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne support.radius 2 (by decide)))
  have smaller : physical.radius < support.radius :=
    ((show physical.radius = physical.radius + 0 by ring1).trans_lt
      (Arithmetic.add_lt_add_left_direct physical.radius_positive physical.radius)).trans_eq doubled
  have lower := Arithmetic.neg_lt_neg_direct smaller
  refine ⟨⟨lower, smaller, lower, smaller⟩, ?_⟩
  unfold Box.Interior.strictBoxGap
  change min (-physical.radius - -support.radius) (min (support.radius - physical.radius)
    (min (-physical.radius - -support.radius) (support.radius - physical.radius))) = _
  have gap : support.radius - physical.radius = physical.radius :=
    (congrArg (fun outer => outer - physical.radius) doubled.symm).trans (by ring1)
  have negativeGap : -physical.radius - -support.radius = physical.radius :=
    (show -physical.radius - -support.radius = support.radius - physical.radius by ring1).trans gap
  have sameMin : min physical.radius physical.radius = physical.radius :=
    Basic.min_eq_left (Basic.le_refl _)
  let minimum := fun left right : Rational => min left right
  have bottom := (congrArg₂ minimum negativeGap gap).trans sameMin
  have middle := (congrArg₂ minimum gap bottom).trans sameMin
  exact (congrArg₂ minimum negativeGap middle).trans sameMin

/-- A centered square at least twice as large pays the original cap's side gap. -/
private theorem strict_support_in_square (physical : Cap original index)
    (radius : Rational) (nonnegative : 0 ≤ radius) (twice : physical.radius * 2 ≤ radius) :
    physical.box.StrictInterior (Box.symmetric radius nonnegative) ∧
      physical.radius ≤ Box.Interior.strictBoxGap physical.box (Box.symmetric radius nonnegative) := by
  have doubled : physical.radius + physical.radius ≤ radius :=
    (show physical.radius + physical.radius = physical.radius * 2 by ring1).trans_le twice
  have smaller : physical.radius < radius :=
    ((show physical.radius = physical.radius + 0 by ring1).trans_lt
      (Arithmetic.add_lt_add_left_direct physical.radius_positive physical.radius)).trans_le doubled
  have lower := Arithmetic.neg_lt_neg_direct smaller
  refine ⟨⟨lower, smaller, lower, smaller⟩, ?_⟩
  change physical.radius ≤ min (-physical.radius - -radius) (min (radius - physical.radius)
    (min (-physical.radius - -radius) (radius - physical.radius)))
  have gap : physical.radius ≤ radius - physical.radius := by
    apply Arithmetic.le_of_sub_nonneg_direct
    exact (Arithmetic.sub_nonneg_direct doubled).trans_eq (by ring1)
  have negativeGap : physical.radius ≤ -physical.radius - -radius :=
    gap.trans_eq (by ring1)
  exact Basic.le_min negativeGap (Basic.le_min gap (Basic.le_min negativeGap gap))

/-- A physical radius at most half the named support radius pays the required side gap.

The two boxes retain their own actual cap radii and all four centered
sides. No additional cap refinement is needed to certify the margin.
-/
public theorem strict_support_of_twice_radius_le (physical support : Cap original index)
    (twice : physical.radius * 2 ≤ support.radius) :
    physical.box.StrictInterior support.box ∧
      physical.radius ≤ Box.Interior.strictBoxGap physical.box support.box :=
  strict_support_in_square physical support.radius support.radius_positive.le twice

/-- The centered support square with twice the physical cap radius. -/
@[expose] public def doubledBox (physical : Cap original index) : Box :=
  Box.symmetric (physical.radius * 2)
    (Arithmetic.mul_nonneg_direct physical.radius_positive.le (by decide))

/-- The doubled square pays the required side gap for its original physical cap. -/
public theorem doubledBox_support (physical : Cap original index) :
    physical.box.StrictInterior physical.doubledBox ∧
      physical.radius ≤ Box.Interior.strictBoxGap physical.box physical.doubledBox :=
  strict_support_in_square physical (physical.radius * 2)
    (Arithmetic.mul_nonneg_direct physical.radius_positive.le (by decide)) (Basic.le_refl _)

/-- A named source cap of at least twice the physical radius contains the doubled support. -/
public theorem doubledBox_refines (physical source : Cap original index)
    (twice : physical.radius * 2 ≤ source.radius) :
    physical.doubledBox.Refines source.box :=
  Box.symmetric_refines _ source.radius_positive.le twice

/-- The two widths of the doubled support total eight times the original radius. -/
public theorem doubledBox_widthSum (physical : Cap original index) :
    physical.doubledBox.widthX + physical.doubledBox.widthY = 8 * physical.radius := by
  change (physical.radius * 2 - -(physical.radius * 2)) +
    (physical.radius * 2 - -(physical.radius * 2)) = 8 * physical.radius
  ring1

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap
