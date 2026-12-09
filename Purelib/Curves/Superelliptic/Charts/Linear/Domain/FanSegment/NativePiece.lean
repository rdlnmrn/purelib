module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.FanSegment.Junction
public import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.ContactIncidence.Ordinate
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Contacts
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Polynomial.Dense.Gaussian.Basic

/-!
# Original native face pieces between actual transverse junctions

A middle cell uses both of its computed signed neighboring contacts
and its original retained clock program. Every prepared chart reading
agrees with the actual initial physical path at its original time.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanSegment.Prepared.Cell

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Projective.Line (GaussianLine)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open ReciprocalSector (ClockPath)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {saved : LinearCharts curve degree} {first last : Canonical} {prepared : Prepared saved first last}

/-- Promote the original interval between two transverse signed junctions to its native face piece.

Both junctions use the same retained middle clock program. The prepared
query at every local unit time reads the original physical trajectory
and keeps the incoming and outgoing signed occurrences of this cell.
-/
def interiorPiece (saved : LinearCharts curve degree) (before middle after : Cell prepared)
    (enteringTime : before.val.upper = middle.val.lower) (leavingTime : middle.val.upper = after.val.lower)
    (beforePath : ClockPath saved (side first last before.val) before.firstPoint before.lastPoint)
    (middlePath : ClockPath saved (side first last middle.val) middle.firstPoint middle.lastPoint)
    (afterPath : ClockPath saved (side first last after.val) after.firstPoint after.lastPoint)
    (incoming : Junction saved before middle enteringTime beforePath middlePath)
    (outgoing : Junction saved middle after leavingTime middlePath afterPath) :
    {piece : ChartPath.Piece saved incoming.1 outgoing.1 // ∀ time : UnitParameter,
      (piece.reading time).ordinate =
        (⟨1, Affine.line first (last - first) (middle.sourceTime time).val⟩ : GaussianLine)} :=
  let selected := side first last middle.val
  let face := Sphere.infinityIndex selected
  let entering := !incoming.2.val
  let leaving := outgoing.2.val
  let startRead := nextLocation_read saved before middle enteringTime middlePath
  let finishSide := (endpoint_sides saved middle middlePath).2
  let finishRead := (endpoint_clocks saved middle middlePath).2
  have enteringFace : (Sphere.pairOccurrence incoming.1.1 entering).1 = face :=
    incoming.2.property.2.1.trans (congrArg Sphere.infinityIndex startRead.1)
  have leavingFace : (Sphere.pairOccurrence outgoing.1.1 leaving).1 = face :=
    outgoing.2.property.1.trans (congrArg Sphere.infinityIndex finishSide)
  have starts : middlePath.1 ⟨0, by decide, by decide⟩ = pairClocks incoming.1.1 entering incoming.1.2 :=
    startRead.2.symm.trans incoming.2.property.2.2.2.symm
  have finishes : middlePath.1 ⟨1, by decide, by decide⟩ = pairClocks outgoing.1.1 leaving outgoing.1.2 :=
    finishRead.symm.trans outgoing.2.property.2.2.1.symm
  let piece := ChartPath.Piece.prepare saved incoming.1 outgoing.1 face entering leaving enteringFace leavingFace
    middlePath.1 middlePath.2.val starts finishes
  have preparedRead := ChartPath.Piece.prepare_face_clocks saved incoming.1 outgoing.1 face entering leaving
    enteringFace leavingFace middlePath.1 middlePath.2.val starts finishes
  ⟨piece, fun time =>
    (piece.reading time).ordinate_eq.trans
      ((congrArg₂ saved.faceOrdinate preparedRead.1 (congrFun preparedRead.2 time)).trans
        ((saved.faceOrdinate_fan selected (middlePath.1 time)).trans
          (congrArg (fun point : Canonical => (⟨1, point⟩ : GaussianLine))
            ((middlePath.2.property time).trans (middle.points_eq time)))))⟩

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanSegment.Prepared.Cell
