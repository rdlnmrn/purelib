module

import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal.FirstChordMove.InitialColumn.Data
public import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal.FirstChordMove.InitialColumn
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStartColumnReverseLine.Trace

/-! # The original packed source of the first reverse chord’s numerical trace -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection

open Purelib.Data
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open SourceOccurrences.ReciprocalChordSampling.HomotopyPayment

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
  {payments : SourcePayments saved initial requested} {sheet : Fin sheets} {index : Fin curve.rootDegree.value}
  {samplerStart bankStart comparisonStart : Nat}

/-- The genuine first-chord reference row starts in the original held strip's complete numerical fibre.

The lifted row consumes the supplied grid's actual paid moves and original
mixing word. Its source column is the strip's column retagged at the actual
first moving occurrence, and the upper mixing clock keeps the same fibre.
-/
public theorem firstChordTrace_sourceData
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart)
    (reference : clocked.radial.HeldSuffixReference clocked.lower clocked.cache) {searchStart : Nat}
    (strip : reference.Strip clocked.selection.row.val searchStart)
    {last : Column clocked.radial.budget strip.depth.val
      (reference.suffixParameterAt clocked.selection.row.val clocked.firstChordOrdinal Subdivision.Endpoint.last)}
    {grid : FibreGrid clocked.radial.budget strip.depth.val
      (reference.suffixParameterAt clocked.selection.row.val clocked.firstChordOrdinal)
      (clocked.firstChordInitialColumn reference strip) last}
    (moves : FibreGrid.Moves grid) (wordRead : moves.original.word = strip.word)
    (paid : FibreGrid.CellSmall clocked.radial.budget strip.depth.val
      (reference.suffixParameterAt clocked.selection.row.val clocked.firstChordOrdinal)) :
    let source := clocked.selection.row.val
    let actual := reference.prepareSuffixReferenceTrace source clocked.firstChordOrdinal moves paid
    actual.sourceData = strip.movingReferenceData := by
  let source := clocked.selection.row.val
  let upper (word : ClockWord strip.depth.val) :=
    (clocked.firstChordInitialColumn reference strip word word.last).data
  have actual := reference.prepareSuffixReferenceTrace_source_data source clocked.firstChordOrdinal moves paid
  exact actual.trans ((congrArg upper wordRead).trans (clocked.firstChordInitialColumn_data reference strip))

end SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
