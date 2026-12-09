module

import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.ContactIncidence
public import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Contacts
public import Purelib.Geometry.Projective.Line.Gaussian
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Square.Cap
import Purelib.Geometry.Rational.Box.Square.Sphere
import Purelib.Geometry.Rational.Box.Square.Symmetric.Norm
import Purelib.Polynomial.Dense.Gaussian.Basic

/-! The projective physical ordinate of the original signed square-sphere contacts. -/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts

open Purelib.Data
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Projective.Line (GaussianLine Proj)
open Purelib.Geometry.Projective.Line.Gaussian.Proj (HasNonzeroCoordinate affine_hasNonzeroCoordinate)
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}

/-- Read a point of the original indexed face in the projective physical ordinate.

The finite face reads its original affine y coordinate. The fan reads the
reciprocal coordinate homogeneously, so its apex reads infinity.
-/
def faceOrdinate (saved : LinearCharts curve degree) (face : Fin 6)
    (clocks : UnitParameter × UnitParameter) : GaussianLine :=
  Sum.elim (fun half => Proj.affine (saved.finitePoint half clocks.1 clocks.2))
    (fun side => ⟨1, saved.fanPoint side clocks.1 clocks.2⟩) (Sphere.decode face)

/-- An original finite face reads its own affine ordinate. -/
theorem faceOrdinate_finite (saved : LinearCharts curve degree) (half : Fin 2)
    (clocks : UnitParameter × UnitParameter) :
    saved.faceOrdinate (Sphere.finiteIndex half) clocks = Proj.affine (saved.finitePoint half clocks.1 clocks.2) := by
  rw [faceOrdinate, Sphere.decode_finiteIndex]
  rfl

/-- An original fan face reads its own reciprocal ordinate. -/
theorem faceOrdinate_fan (saved : LinearCharts curve degree) (side : Fin 4)
    (clocks : UnitParameter × UnitParameter) :
    saved.faceOrdinate (Sphere.infinityIndex side) clocks = ⟨1, saved.fanPoint side clocks.1 clocks.2⟩ := by
  rw [faceOrdinate, Sphere.decode_infinityIndex]
  rfl

/-- Each original face ordinate has a nonzero homogeneous coordinate. -/
theorem faceOrdinate_valid (saved : LinearCharts curve degree) (face : Fin 6)
    (clocks : UnitParameter × UnitParameter) : HasNonzeroCoordinate (saved.faceOrdinate face clocks) := by
  unfold faceOrdinate
  cases Sphere.decode face with
  | inl half => exact affine_hasNonzeroCoordinate (saved.finitePoint half clocks.1 clocks.2)
  | inr _ =>
    exact Or.inl (show (1 : Canonical) ≠ 0 by decide)

section QueryOrdinate

variable {saved : LinearCharts curve degree} {index : Fin 6} {outer inner : UnitParameter}

/-- Read the retained scalar ordinate from either original local query. -/
private def queryOrdinate (position : Sum (Fin 2) (Fin 4))
    (query : saved.QueryAt position outer inner) : GaussianLine :=
  Sum.rec (motive := fun actual => saved.QueryAt actual outer inner → GaussianLine)
    (fun half (finite : saved.FiniteQuery half outer inner) => Proj.affine finite.point)
    (fun side (fan : saved.FanQuery side outer inner) => ⟨1, fan.point⟩) position query

/-- An actual face query reads its original physical projective ordinate.

The finite branch reads the saved affine point. The fan branch reads its
saved true reciprocal point, including the zero denominator at the apex.
-/
def FaceQuery.ordinate (query : saved.FaceQuery index outer inner) : GaussianLine :=
  queryOrdinate query.position query.reading

/-- The saved query ordinate is the original indexed face map at its same two supplied clocks. -/
theorem FaceQuery.ordinate_eq (query : saved.FaceQuery index outer inner) :
    query.ordinate = saved.faceOrdinate index (outer, inner) := by
  let ordinateAt : Sum (Fin 2) (Fin 4) → GaussianLine :=
    Sum.elim (fun half => Proj.affine (saved.finitePoint half outer inner))
      (fun side => ⟨1, saved.fanPoint side outer inner⟩)
  have read (position : Sum (Fin 2) (Fin 4)) (actual : saved.QueryAt position outer inner) :
      queryOrdinate position actual = ordinateAt position := by
    cases position with
    | inl half =>
      exact congrArg Proj.affine (FiniteQuery.point_eq (half := half) actual)
    | inr side =>
      exact congrArg (fun point : Canonical => (⟨1, point⟩ : GaussianLine))
        (FanQuery.point_eq (side := side) actual)
  exact (read query.position query.reading).trans (congrArg ordinateAt query.position_eq)

end QueryOrdinate

namespace SphereContact

/-- Read one original paired occurrence at its native clocks for that pair. -/
private abbrev pairedOrdinate (saved : LinearCharts curve degree) (pair : Sphere.SidePair)
    (reversed : Bool) (time : UnitParameter) : GaussianLine :=
  saved.faceOrdinate (Sphere.pairOccurrence pair reversed).1 (pairClocks pair reversed time)

/-- The two native clocks of each real contact produce equivalent projective ordinates. -/
private theorem pairedOrdinate_equivalent (saved : LinearCharts curve degree) (pair : Sphere.SidePair)
    (time : UnitParameter) :
    (pairedOrdinate saved pair false time).Equivalent (pairedOrdinate saved pair true time) := by
  cases pair with
  | inl diagonal =>
    cases diagonal
    change (saved.faceOrdinate (Sphere.finiteIndex 0)
      (reverseTime time, ⟨1, by decide, by decide⟩)).Equivalent
      (saved.faceOrdinate (Sphere.finiteIndex 1) (reverseTime time, ⟨0, by decide, by decide⟩))
    rewrite [saved.faceOrdinate_finite, saved.faceOrdinate_finite, saved.finite_diagonal]
    exact Proj.Equivalent.refl _
  | inr kind =>
    cases kind with
    | inl side =>
      let next := Successor.cyclicSuccessor (by decide) side
      change (saved.faceOrdinate (Sphere.infinityIndex side) (time, ⟨0, by decide, by decide⟩)).Equivalent
        (saved.faceOrdinate (Sphere.infinityIndex next) (time, ⟨1, by decide, by decide⟩))
      rewrite [saved.faceOrdinate_fan, saved.faceOrdinate_fan, saved.fan_radial]
      exact Proj.Equivalent.refl _
    | inr side =>
      let point := edgePoint saved.radius side time.val
      have onBoundary := edgePoint_onBoundary saved.radius_positive.le side time.property
      have lower : saved.radius ^ 2 ≤ normSq point :=
        (Symmetric.Norm.symmetric_boundary_norm_bounds saved.radius_positive.le onBoundary).1
      have nonzero : point ≠ 0 := fun zero =>
        (Rat.Fraction.Order.Arithmetic.pow_pos_direct saved.radius_positive 2).2
          (lower.trans_eq ((congrArg normSq zero).trans Gaussian.Norm.Basic.normSq_zero))
      change (saved.faceOrdinate (Sphere.finiteIndex (Sphere.outerHalf side))
        (sideClocks (Sphere.outerSide side) time)).Equivalent
        (saved.faceOrdinate (Sphere.infinityIndex side) (⟨1, by decide, by decide⟩, reverseTime time))
      let unit : UnitParameter := ⟨1, by decide, by decide⟩
      let clocks := sideClocks (Sphere.outerSide side) time
      have finiteRead : saved.finitePoint (Sphere.outerHalf side) clocks.1 clocks.2 = point :=
        saved.finite_outer side time
      have fanRead : saved.fanPoint side unit (reverseTime time) = point⁻¹ :=
        saved.fan_outer side time
      have first : saved.faceOrdinate (Sphere.finiteIndex (Sphere.outerHalf side)) clocks = Proj.affine point :=
        (saved.faceOrdinate_finite (Sphere.outerHalf side) clocks).trans (congrArg Proj.affine finiteRead)
      have second : saved.faceOrdinate (Sphere.infinityIndex side) (unit, reverseTime time) = ⟨1, point⁻¹⟩ :=
        (saved.faceOrdinate_fan side (unit, reverseTime time)).trans
          (congrArg (fun q : Canonical => (⟨1, q⟩ : GaussianLine)) fanRead)
      have coincide : (Proj.affine point).Equivalent (⟨1, point⁻¹⟩ : GaussianLine) :=
        (Canonical.mul_inv_cancel point nonzero).trans (Gaussian.Basic.one_mul 1).symm
      exact Eq.mpr (congrArg₂ Proj.Equivalent first second) coincide

/-- The actual side occurrence and its original opposite read the same projective point.

The source keeps its own local clock and the opposite reads the reversed
clock. Both occurrences come from the checked pairing of the saved atlas.
-/
theorem sideOrdinate_equivalent (saved : LinearCharts curve degree) (occurrence : Fin 6 × Fin 3)
    (time : UnitParameter) :
    let route := Sphere.sidePair occurrence
    let mate := Sphere.pairOccurrence route.1 (!route.2)
    (saved.faceOrdinate occurrence.1 (sideClocks occurrence.2 time)).Equivalent
      (saved.faceOrdinate mate.1 (sideClocks mate.2 (reverseTime time))) := by
  let route := Sphere.sidePair occurrence
  let pairedTime := if route.2 then reverseTime time else time
  let mate := Sphere.pairOccurrence route.1 (!route.2)
  have first : pairedOrdinate saved route.1 route.2 pairedTime =
      saved.faceOrdinate occurrence.1 (sideClocks occurrence.2 time) :=
    congrArg₂ saved.faceOrdinate
      (congrArg Prod.fst (Sphere.pairOccurrence_sidePair occurrence.1 occurrence.2))
      (sideClocks_covered occurrence time)
  have second : pairedOrdinate saved route.1 (!route.2) pairedTime =
      saved.faceOrdinate mate.1 (sideClocks mate.2 (reverseTime time)) :=
    congrArg (saved.faceOrdinate mate.1) (mateClocks_eq occurrence time)
  have paired := pairedOrdinate_equivalent saved route.1 pairedTime
  have directed : (pairedOrdinate saved route.1 route.2 pairedTime).Equivalent
      (pairedOrdinate saved route.1 (!route.2) pairedTime) := by
    let read := pairedOrdinate saved route.1
    have ordered (reversed : Bool) :
        (read reversed pairedTime).Equivalent (read (!reversed) pairedTime) := by
      cases reversed
      · exact paired
      · exact Proj.Equivalent.symm paired
    exact ordered route.2
  exact Eq.mp (congrArg₂ Proj.Equivalent first second) directed

end SphereContact

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts
