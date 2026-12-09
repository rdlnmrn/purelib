module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain
public import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Contacts
import Purelib.Data.Fin
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Conjugate.Arithmetic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Tactic.Ring

/-!
# Clock normalization within a selected original reciprocal fan sector

The physical sector chooses a maximal signed coordinate of the conjugate
of the supplied true reciprocal point. Both boundary rays stay in that
particular original sector, and the zero reading remains its actual apex.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts

open Purelib.Data
open Purelib.Data.Fin (cases_induction)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}

/-- The closed angular sector of the original reciprocal fan side. -/
@[expose] def ReciprocalSector (side : Fin 4) (point : Canonical) : Prop :=
  Box.Square.Bounds point.conj (sideWeight point.conj side)

/-- Each original signed coordinate of an inverse reads the same conjugate coordinate divided by quadrance. -/
private theorem sideWeight_inv (point : Canonical) (side : Fin 4) :
    sideWeight point⁻¹ side = sideWeight point.conj side / normSq point := by
  rewrite [Gaussian.Field.inv_eq point]
  have negated (value : Rational) : -(value / normSq point) = -value / normSq point := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  refine cases_induction ?_ (fun following => ?_) side
  · exact negated (-point.im)
  · refine cases_induction ?_ (fun remaining => ?_) following
    · rfl
    · refine cases_induction ?_ (fun final => ?_) remaining
      · rfl
      · refine cases_induction ?_ (fun empty => ?_) final
        · exact negated point.re
        · exact (Nat.not_lt_zero _ empty.isLt).elim

/-- A bound over the original four signed coordinates applies at each bounded position. -/
private theorem weight_le {point : Canonical} {maximum : Rational}
    (bounded : Box.Square.Bounds point maximum) (side : Fin 4) : sideWeight point side ≤ maximum := by
  refine cases_induction ?_ (fun following => ?_) side
  · exact bounded.1
  · refine cases_induction ?_ (fun remaining => ?_) following
    · exact bounded.2.1
    · refine cases_induction ?_ (fun final => ?_) remaining
      · exact bounded.2.2.1
      · refine cases_induction ?_ (fun empty => ?_) final
        · exact bounded.2.2.2
        · exact (Nat.not_lt_zero _ empty.isLt).elim

/-- A nonzero physical sector reading inverts to the same original dominant signed source side. -/
theorem ReciprocalSector.inverse_bounds {point : Canonical} {side : Fin 4}
    (member : ReciprocalSector side point) (nonzero : point ≠ 0) :
    Box.Square.Bounds point⁻¹ (sideWeight point⁻¹ side) := by
  have normPositive : 0 < normSq point := Gaussian.Norm.Basic.normSq_pos nonzero
  have inverseWeight (position : Fin 4) : sideWeight point⁻¹ position ≤ sideWeight point⁻¹ side := by
    rewrite [sideWeight_inv point position, sideWeight_inv point side]
    exact (Fraction.Order.Field.div_le_iff_pos normPositive).mpr
      ((weight_le member position).trans_eq
        (Fraction.Field.div_mul_cancel_of_ne (sideWeight point.conj side) (normSq point) normPositive.ne').symm)
  exact ⟨inverseWeight 0, inverseWeight 1, inverseWeight 2, inverseWeight 3⟩

/-- Locate the same true reciprocal point on its supplied original closed fan sector.

Small-square membership pays the original radial quotient. At a tie the
specified side and its native limits remain the owner. Zero follows the
same fan face at the genuine collapsed apex without using reciprocal division.
-/
def locateSmallReciprocalPointOnSide (saved : LinearCharts curve degree) (side : Fin 4) (point : Canonical)
    (inside : (Box.symmetric (reciprocalDomainRadius saved.radius)
      (reciprocalDomainRadius_positive saved.radius_positive).le).Contains point)
    (sector : ReciprocalSector side point) :
    {location : saved.FanLocation point // location.1 = side} := by
  by_cases zero : point = 0
  · let apex : UnitParameter := ⟨0, by decide, by decide⟩
    exact ⟨⟨side, ⟨(apex, apex), (saved.fan_apex side apex).trans zero.symm⟩⟩, rfl⟩
  · have outside := inverse_outside_of_small saved.radius_positive point zero inside
    let retained := locateExteriorOnSide saved.radius saved.radius_positive point⁻¹ outside side
      (sector.inverse_bounds zero)
    let selected := retained.val
    let outer : UnitParameter := ⟨selected.2.val.1, selected.2.property.1.le, selected.2.property.2.1⟩
    let sourceTime : UnitParameter := ⟨selected.2.val.2, selected.2.property.2.2.1, selected.2.property.2.2.2.1⟩
    let inner := reverseTime sourceTime
    have value : saved.fanPoint selected.1 outer inner = point :=
      (selected.reciprocal_read saved.radius_positive outside).trans (Canonical.inv_inv_nonzero point zero)
    exact ⟨⟨selected.1, ⟨(outer, inner), value⟩⟩, retained.property⟩

/-- The two original fan clocks satisfy exact signed reciprocal-coordinate equations.

Both products use the source side supplied to the selector. The first
reads the actual fan radial clock, and the second reads the reversed
inner clock without reselecting or recomputing either clock.
-/
theorem locateSmallReciprocalPointOnSide_weights (saved : LinearCharts curve degree)
    (side : Fin 4) (point : Canonical)
    (inside : (Box.symmetric (reciprocalDomainRadius saved.radius)
      (reciprocalDomainRadius_positive saved.radius_positive).le).Contains point)
    (sector : ReciprocalSector side point) (nonzero : point ≠ 0) :
    let clocks := (saved.locateSmallReciprocalPointOnSide side point inside sector).val.2.val
    let normal := sideWeight point.conj side
    let tangent := sideWeight point.conj (cyclicSuccessor (by decide) side)
    clocks.1.val * normal = saved.radius * normSq point ∧
      clocks.2.val * (2 * normal) = normal - tangent := by
  unfold locateSmallReciprocalPointOnSide
  rewrite [dite_eq_right nonzero]
  let retained := locateExteriorOnSide saved.radius saved.radius_positive point⁻¹
    (inverse_outside_of_small saved.radius_positive point nonzero inside) side (sector.inverse_bounds nonzero)
  let radial := retained.val.2.val.1
  let time := retained.val.2.val.2
  let normal := sideWeight point.conj side
  let tangent := sideWeight point.conj (cyclicSuccessor (by decide) side)
  let quadrance := normSq point
  change radial * normal = saved.radius * quadrance ∧ (1 - time) * (2 * normal) = normal - tangent
  have normPositive : 0 < quadrance := Gaussian.Norm.Basic.normSq_pos nonzero
  have weights := retained.val.rim_weights
  have normalWeight : sideWeight point⁻¹ retained.val.1 = normal / quadrance :=
    (congrArg (sideWeight point⁻¹) retained.property).trans (sideWeight_inv point side)
  have tangentWeight : sideWeight point⁻¹ (cyclicSuccessor (by decide) retained.val.1) = tangent / quadrance :=
    (congrArg (fun index => sideWeight point⁻¹ (cyclicSuccessor (by decide) index)) retained.property).trans
      (sideWeight_inv point (cyclicSuccessor (by decide) side))
  have cross (coordinate value : Rational) (read : radial * (coordinate / quadrance) = value) :
      radial * coordinate = value * quadrance := by
    calc
      _ = radial * ((coordinate / quadrance) * quadrance) :=
        congrArg (radial * ·) (Fraction.Field.div_mul_cancel_of_ne coordinate _ normPositive.ne').symm
      _ = (radial * (coordinate / quadrance)) * quadrance := by ring1
      _ = _ := congrArg (· * quadrance) read
  have normalRead : radial * normal = saved.radius * quadrance :=
    cross _ _ ((congrArg (radial * ·) normalWeight).symm.trans weights.1)
  have tangentRead : radial * tangent = (-saved.radius + 2 * saved.radius * time) * quadrance :=
    cross _ _ ((congrArg (radial * ·) tangentWeight).symm.trans weights.2)
  have turn : tangent = (2 * time - 1) * normal := by
    apply Fraction.mul_left_cancel_of_nonzero retained.val.2.property.1.ne'
    calc
      radial * tangent = (-saved.radius + 2 * saved.radius * time) * quadrance := tangentRead
      _ = (2 * time - 1) * (saved.radius * quadrance) := by ring1
      _ = (2 * time - 1) * (radial * normal) := congrArg ((2 * time - 1) * ·) normalRead.symm
      _ = radial * ((2 * time - 1) * normal) := by ring1
  refine ⟨normalRead, ?_⟩
  rewrite [turn]
  ring1

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts
