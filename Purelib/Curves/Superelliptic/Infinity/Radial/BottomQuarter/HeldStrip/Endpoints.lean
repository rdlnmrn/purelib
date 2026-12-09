module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip

/-! # The two original reflected endpoint fibres and lower matching of a held bottom strip -/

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

namespace Strip

variable {reference : radial.HeldSuffixReference lower suffix} {row : saved.sources.BottomRightRow} {searchStart : Nat}

/-- The first actual lower row starts with the original first reflected target fibre. -/
public theorem first_fibre (strip : reference.Strip row searchStart) :
    let word := strip.word
    let first := strip.starts.get 0
    HEq (first.1.val word word.first)
      (radial.perimeter.rows.get ⟨0, saved.sources.keys_positive⟩).targetFirstFibre :=
  (strip.starts.get 0).1.property.1

/-- The complete strip ends at the original bottom-right target fibre. -/
public theorem last_fibre (strip : reference.Strip row searchStart) :
    let word := strip.word
    let last := strip.finishes.get (Fin.last (bottomRightIndex row).val)
    HEq (last.1.val word word.first) (radial.perimeter.rows.get (bottomRightIndex row)).targetLastFibre :=
  (strip.finishes.get (Fin.last (bottomRightIndex row).val)).1.property.1

end Strip
end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
