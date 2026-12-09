module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStart.Column
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStartParameter.Suffix

/-! # The same complete fibre columns at consecutive original reversed suffix occurrences -/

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

/-- Retag the supplied complete column at the next original reversed occurrence's first clock. -/
public def nextSuffixColumn (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow)
    (index next : Fin (lowerSuffixEdges lower suffix).length) (following : next.val = index.val + 1) {depth : Nat}
    (column : Column radial.budget depth (reference.suffixParameterAt row index Subdivision.Endpoint.last)) :
    Column radial.budget depth (reference.suffixParameterAt row next Subdivision.Endpoint.first) :=
  Column.atParameters column _ (reference.suffixParameter_adjacent row index next following)

/-- The next ordered occurrence uses every complete fibre of the supplied predecessor column. -/
public theorem nextSuffixColumn_data (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow)
    (index next : Fin (lowerSuffixEdges lower suffix).length) (following : next.val = index.val + 1) {depth : Nat}
    (column : Column radial.budget depth (reference.suffixParameterAt row index Subdivision.Endpoint.last))
    (word : ClockWord depth) (mix : Fin word.val.length) :
    HEq (reference.nextSuffixColumn row index next following column word mix) (column word mix) :=
  Column.atParameters_data column _ (reference.suffixParameter_adjacent row index next following) word mix

namespace Strip

variable {reference : radial.HeldSuffixReference lower suffix}
  {row : saved.sources.BottomRightRow} {searchStart : Nat}

/-- Enter the actual reversed suffix using the original retained handoff column. -/
public def firstSuffixColumn (strip : reference.Strip row searchStart) :
    Column radial.budget strip.depth.val
      (reference.suffixParameterAt row reference.index.val Subdivision.Endpoint.first) :=
  Column.atParameters strip.movingColumn _
    (fun mix => (reference.suffixParameter_first row Subdivision.Endpoint.first mix).symm)

/-- The actual first reversed occurrence reuses each complete fibre of the retained handoff column. -/
public theorem firstSuffixColumn_data (strip : reference.Strip row searchStart)
    (mix : Fin strip.word.val.length) :
    HEq (strip.firstSuffixColumn strip.word mix) (strip.movingColumn strip.word mix) :=
  Column.atParameters_data strip.movingColumn _
    (fun time => (reference.suffixParameter_first row Subdivision.Endpoint.first time).symm) strip.word mix

end Strip

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
