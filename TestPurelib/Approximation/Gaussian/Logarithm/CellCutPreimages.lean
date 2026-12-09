module

import Purelib.RationalFunctions.Curve.Logarithm.Reversal
import TestPurelib.Approximation.Gaussian.Logarithm.PolynomialPath

/-!
# Original-cell cut preimages

The original nonlinear curve's retained cell and its genuine complementary
parameter reversal supply cut preimages for the same supplied restriction covers.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.CellCutPreimages

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Curve
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.RationalCurve.Logarithm
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Geometry.Rational.Plane.Turn.Path

private def prepared := Turning.Prepared.ofDifferential PolynomialPath.differential
  PolynomialPath.source.time PolynomialPath.target.time

private def reversedMap := RationalPolynomial.compose (Cell.map PolynomialPath.cell)
  (RationalPolynomial.affine 1 (-1))

private def reversed : Cell.Reversal PolynomialPath.cell :=
  Cell.Reversal.ofMap PolynomialPath.cell reversedMap
    (Parameterization.reversal_of_compose _ _ _ (Cell.parameterization PolynomialPath.cell).defined rfl rfl)

private def forward := Cell.Oriented.forward PolynomialPath.cell
private def backward := Cell.Oriented.backward PolynomialPath.cell reversed

/-- The real coordinate of the actual original map covers the supplied original forward cuts. -/
theorem forwardCuts
    (cover : Cover (prepared.edge.restrict PolynomialPath.source.time PolynomialPath.target.time)
      (Cell.Oriented.physicalInterval forward)) :
    Cover.CutPreimages cover
      (fun parameter => ((Cell.map PolynomialPath.cell).eval (Gaussian.Cast.Path.ofCoordinate parameter)).re)
      ⟨0, 1, by decide⟩ :=
  Cell.Oriented.cutPreimages prepared forward cover

/-- The genuine descending map covers the supplied reversed restriction's sorted cuts. -/
theorem backwardCuts
    (cover : Cover (prepared.edge.restrict PolynomialPath.target.time PolynomialPath.source.time).reverse
      (Cell.Oriented.physicalInterval backward)) :
    Cover.CutPreimages cover
      (fun parameter => ((Cell.Reversal.map reversed).eval (Gaussian.Cast.Path.ofCoordinate parameter)).re)
      ⟨0, 1, by decide⟩ :=
  Cell.Oriented.cutPreimages prepared backward cover

/-- The actual clearance-backed forward restriction scan supplies its own original cover. -/
theorem forwardRestrictionCuts {parameter : Rational} (whole : Winding.Comparison prepared.edge parameter)
    (strict : PolynomialPath.source.time < PolynomialPath.target.time)
    (sourceInside : whole.interval.Contains PolynomialPath.source.time)
    (targetInside : whole.interval.Contains PolynomialPath.target.time) :
    let scan := Winding.Comparison.ofClearance
      (prepared.edge.restrict PolynomialPath.source.time PolynomialPath.target.time)
      whole.traversal.positive strict (whole.retained_clearance.restrict ⟨sourceInside.1, targetInside.2⟩)
    Cover.CutPreimages scan.traversal.cover
      (fun time => ((Cell.map PolynomialPath.cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re)
      ⟨0, 1, by decide⟩ :=
  Cell.Oriented.cutPreimages prepared forward _

/-- The genuine descending entry's retained forward scan supplies its own sorted cover. -/
theorem backwardRestrictionCuts {parameter : Rational} (whole : Winding.Comparison prepared.edge parameter)
    (strict : PolynomialPath.source.time < PolynomialPath.target.time)
    (sourceInside : whole.interval.Contains PolynomialPath.source.time)
    (targetInside : whole.interval.Contains PolynomialPath.target.time) :
    let scan := Winding.Reversal.ofClearance
      (prepared.edge.restrict PolynomialPath.target.time PolynomialPath.source.time)
      whole.traversal.positive strict (whole.retained_clearance.restrict ⟨sourceInside.1, targetInside.2⟩)
    Cover.CutPreimages scan.original.traversal.cover
      (fun time => ((Cell.Reversal.map reversed).eval (Gaussian.Cast.Path.ofCoordinate time)).re)
      ⟨0, 1, by decide⟩ :=
  Cell.Oriented.cutPreimages prepared backward _

/-- The original forward restriction scan has a lift using its selected map. -/
theorem forwardRestrictionLift {parameter : Rational} (whole : Winding.Comparison prepared.edge parameter)
    (strict : PolynomialPath.source.time < PolynomialPath.target.time)
    (sourceInside : whole.interval.Contains PolynomialPath.source.time)
    (targetInside : whole.interval.Contains PolynomialPath.target.time) :
    let scan := Winding.Comparison.ofClearance
      (prepared.edge.restrict PolynomialPath.source.time PolynomialPath.target.time)
      whole.traversal.positive strict (whole.retained_clearance.restrict ⟨sourceInside.1, targetInside.2⟩)
    Cover.CutLift scan.traversal.cover
      (fun time => ((Cell.map PolynomialPath.cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re) 0 1 :=
  Cell.Oriented.cutLift prepared forward _

/-- The original reversed restriction scan has a lift using its actual descending map at complementary time. -/
theorem backwardRestrictionLift {parameter : Rational} (whole : Winding.Comparison prepared.edge parameter)
    (strict : PolynomialPath.source.time < PolynomialPath.target.time)
    (sourceInside : whole.interval.Contains PolynomialPath.source.time)
    (targetInside : whole.interval.Contains PolynomialPath.target.time) :
    let scan := Winding.Reversal.ofClearance
      (prepared.edge.restrict PolynomialPath.target.time PolynomialPath.source.time)
      whole.traversal.positive strict (whole.retained_clearance.restrict ⟨sourceInside.1, targetInside.2⟩)
    Cover.CutLift scan.original.traversal.cover
      (fun time => ((Cell.Reversal.map reversed).eval (Gaussian.Cast.Path.ofCoordinate (1 - time))).re) 0 1 :=
  Cell.Oriented.cutLift prepared backward _

/-- Both selected orientations retain a sorted lift when the original cell has zero physical width. -/
theorem stationaryLifts {curve : RationalCurve}
    {point : BranchAt curve} {start stop : Rational} (p : Turning.Prepared curve start stop)
    (cell : Cell p.differential point point) (reversal : Cell.Reversal cell)
    (forwardCover : Cover (Cell.Oriented.coverEdge p (Cell.Oriented.forward cell))
      (Cell.Oriented.physicalInterval (Cell.Oriented.forward cell)))
    (backwardCover : Cover (Cell.Oriented.coverEdge p (Cell.Oriented.backward cell reversal))
      (Cell.Oriented.physicalInterval (Cell.Oriented.backward cell reversal))) :
    Cover.CutLift forwardCover (Cell.Oriented.sortedReading (Cell.Oriented.forward cell)) 0 1 ∧
      Cover.CutLift backwardCover (Cell.Oriented.sortedReading (Cell.Oriented.backward cell reversal)) 0 1 :=
  ⟨Cell.Oriented.cutLift p _ forwardCover, Cell.Oriented.cutLift p _ backwardCover⟩

end TestPurelib.Approximation.Gaussian.Logarithm.CellCutPreimages
