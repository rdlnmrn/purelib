module

public import Purelib.Curves.Legendre.PicardLefschetz
public import Purelib.Curves.Legendre.Periods.Fibre.Paired.CutIntersection.Monodromy
import Purelib.Data.Vector.Basic

/-! Comparison of the local Legendre twist with the geometric cut-bank monodromy. -/

public section

namespace Purelib.Curves.Legendre.PicardLefschetz

open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid
open Purelib.Curves.Legendre.Periods.Fibre
open Purelib.Curves.Legendre.Periods.Fibre.BranchLabels
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Sewing.CutIntersection.CutBoundaryWord.IntegralPairing
open Purelib.Curves.Legendre.Degeneration (fixedLabel)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector.Basic (vectorOfFn)

/-- Cut-bank realization law: on any real regular fibre in `(0, 1)`, the Stage-2 monodromy
agrees with the literal geometric intersection double-correction against the retained
moving-to-fixed collision pair in `monodromyCoordinates`. -/
theorem monodromy_eq_cutBank_doubleCorrection
    {parameter : Canonical} {frame : Paths.Frame parameter}
    {branches : BranchIsolation.Data (frameCurve frame)}
    {higher : 1 < (frameCurve frame).polynomial.natDegree}
    {base : FramedPuncturedGrid (frameCurve frame) branches higher}
    {lifted : LiftedPuncturedGrid base}
    {bank : BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank lifted}
    {sheet : Fin 2}
    {ordered : BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank.Ordered bank sheet}
    {paired : OrderedBranchPairs.Ordered.Paired ordered}
    {prepared : Paired.PeriodPrograms.Prepared paired}
    {cut : Paired.PeriodCoordinates.CutBank prepared}
    {word : List (OrientedEdge lifted.vertices.count)}
    {row : Paired.PeriodCoordinates.ClosedCoordinates word cut.integral}
    (labels : BranchLabels frame base.bank.toBranchCellBank)
    (real : parameter.im = 0) (positive : 0 < parameter.re) (unit : parameter.re < 1)
    (reference : Paired.ReferenceIntersections.CutBank.ReferenceReduction cut)
    (site : Fin 2)
    (pair : BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank.Pair
      bank (labels.val.backward 1) (labels.val.backward (fixedLabel site)) sheet)
    (coordinates : BasedBranchCutCoordinates.Pair.CutCoordinates pair cut.integral)
    (basis : Paired.SpanningRows.BasisCoordinates cut
      (BasedBranchIntersectionRelations.Pair.CutCoordinates.asClosed coordinates))
    (source : Paired.SpanningRows.BasisCoordinates cut row) :
    let initial := monodromyCoordinates source
    (legendrePicardLefschetzTheorem site).action.monodromy initial =
      vectorOfFn (fun index =>
        initial index +
          2 * SpanningCoordinates.intersection row.span coordinates.span *
            monodromyCoordinates basis index) :=
  ((legendrePicardLefschetzTheorem site).compatibility.agrees_with_matrix (monodromyCoordinates source)).trans
    (collision_doubleCorrection labels real positive unit reference site pair coordinates basis source)

end Purelib.Curves.Legendre.PicardLefschetz

end
