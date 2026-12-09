module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.FanSegment.Junction
public import Purelib.Curves.Superelliptic.Charts.Linear.FaceCone.ChartPath.ClockConcatenation
import Purelib.Curves.Superelliptic.Charts.Linear.Domain.ApexPath
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Polynomial.Dense.Gaussian.Basic

/-!
# Concatenate two real reciprocal restrictions of the same fan face

Both original interval restrictions retain their supplied native
programs and whole-segment times. Their exact nonzero same-face endpoint
readback pays the joint bound when both are viewed as one face piece.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanSegment.Prepared.Cell

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open ReciprocalSector (ClockPath)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {saved : LinearCharts curve degree} {first middle next last : Canonical}
  {originalBefore : Prepared saved first middle} {originalAfter : Prepared saved next last}

/-- Concatenate the actual original physical readings of the two retained restrictions. -/
def concatenatedSource (before : Cell originalBefore) (after : Cell originalAfter) (time : UnitParameter) :
    Canonical :=
  (ChartPath.concatenateTime time).elim
    (fun unit => Affine.line first (middle - first) (before.sourceTime unit).val)
    (fun unit => Affine.line next (last - next) (after.sourceTime unit).val)

/-- Bound the joined original reciprocal clocks without changing either piece's physical path.

The shared point lies in the same original sector and is nonzero. Its
exact native clock agreement pays the split. The two original affine
restrictions can come from different successive segments of a path.
-/
def concatenateSameSector (saved : LinearCharts curve degree)
    {originalBefore : Prepared saved first middle} {originalAfter : Prepared saved next last}
    (before : Cell originalBefore) (after : Cell originalAfter) (following : before.lastPoint = after.firstPoint)
    (oldPath : ClockPath saved (side first middle before.val) before.firstPoint before.lastPoint)
    (nextPath : ClockPath saved (side next last after.val) after.firstPoint after.lastPoint)
    (nonzero : before.lastPoint ≠ 0) (same : side first middle before.val = side next last after.val) :
    let clocks := ChartPath.concatenateClocks oldPath.1 nextPath.1
    {_bound : ChartPath.ClockBounds clocks // ∀ time : UnitParameter,
      saved.fanPoint (side first middle before.val) (clocks time).1 (clocks time).2 =
        concatenatedSource before after time} := by
  let left := before.finishLocation saved oldPath
  let afterStart := after.startLocation saved nextPath
  let right := ApexPath.Prepared.transport following.symm afterStart
  have rightSide := (ApexPath.Prepared.transport_side following.symm afterStart).trans
    (after.endpoint_sides saved nextPath).1
  have rightClocks := (ApexPath.Prepared.transport_clocks following.symm afterStart).trans
    (after.endpoint_clocks saved nextPath).1
  have sameSide : left.1 = right.1 :=
    (before.endpoint_sides saved oldPath).2.trans (same.trans rightSide.symm)
  have kept := FanLocation.sameSide_clocks saved left right nonzero sameSide
  have endpoint : oldPath.1 ⟨1, by decide, by decide⟩ = nextPath.1 ⟨0, by decide, by decide⟩ :=
    (before.endpoint_clocks saved oldPath).2.symm.trans (kept.trans rightClocks)
  refine ⟨oldPath.2.val.concatenate nextPath.2.val endpoint, fun time => ?_⟩
  unfold concatenatedSource
  rewrite [ChartPath.concatenateClocks_read]
  cases ChartPath.concatenateTime time with
  | inl early => exact (oldPath.2.property early).trans (before.points_eq early)
  | inr late =>
    exact ((congrArg (fun side => saved.fanPoint side (nextPath.1 late).1 (nextPath.1 late).2) same).trans
      (nextPath.2.property late)).trans (after.points_eq late)

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanSegment.Prepared.Cell
