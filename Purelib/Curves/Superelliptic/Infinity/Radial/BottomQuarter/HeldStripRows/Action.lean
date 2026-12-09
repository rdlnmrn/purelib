module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.Rows

/-! # The retained lower matching of one actual comparison row -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial.HeldSuffixReference

open Purelib
open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open SourceOccurrences.ReciprocalChordSampling.HomotopyPayment

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
  {payments : SourcePayments saved initial requested} {radial : Radial payments}
  {lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth)}
  {suffix : Prepared.SourceOutputs.ToEnd lower}

/-- Read the original lower matching of the prepared row without re-running its move builders. -/
@[expose] public def PreparedRow.lowerMatching
    {reference : radial.HeldSuffixReference lower suffix} {index : Fin saved.sources.keys.length}
    {depth : Nat} {word : ClockWord depth} {parts : FibreGrid.ClockEdges depth}
    {left : reference.StartColumn index word}
    {right : radial.HeldSuffixFinishColumn index reference.edge.val reference.inverse.val reference.delta.val word}
    {first : FibreGrid.ColumnMoves word parts (reference.parameterAt index Subdivision.Endpoint.first) left.val}
    {last : FibreGrid.ColumnMoves word parts (reference.parameterAt index Subdivision.Endpoint.last) right.val}
    (savedRow : reference.PreparedRow index word parts left right first last) :
    Fin.Bijection payments.bank.degree.val.value payments.bank.degree.val.value :=
  let moves : FibreGrid.Moves savedRow.1.val := savedRow.2.val
  moves.row moves.original.word.first

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
