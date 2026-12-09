module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStart.Column
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves.Trace
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.Curves.Superelliptic.Infinity.Radial.SeedFrames.Target

/-! # The complete retained upper fibre at the moving grid’s first column -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial.HeldSuffixReference

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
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
open SourceOccurrences (ReciprocalReflection)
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

variable {reference : radial.HeldSuffixReference lower suffix}
  {row : saved.sources.BottomRightRow} {searchStart : Nat}

/-- The complete original packed fibre at the last mixing clock of the moving grid's first column. -/
@[expose] public def movingReferenceData (strip : reference.Strip row searchStart) :
    (point : Canonical) × PSigma fun paid : radial.reflection.floor ≤ normSq point =>
      ParameterBudget.FibreAt radial.budget point paid :=
  let word := strip.word
  (strip.movingColumn word word.last).data

/-- The moving grid’s first upper endpoint retains the exact original radial seed data. -/
public theorem movingReferenceData_eq (strip : reference.Strip row searchStart) :
    let zero : Fin saved.sources.keys.length := ⟨0, saved.sources.keys_positive⟩
    strip.movingReferenceData = (radial.first.get zero).data := by
  let index : Fin saved.sources.keys.length := ⟨0, saved.sources.keys_positive⟩
  let rowAtOrigin := radial.perimeter.rows.get index
  let word := strip.word
  let endpoint := strip.movingColumn word word.last
  let anchor := rowAtOrigin.targetFirstFibre
  have sourceRead : ReciprocalReflection.sourceAt index = saved.occurrences.firstSource := Fin.ext rfl
  have atAnchor : rowAtOrigin.2.val.program 0 = radial.reflection.base⁻¹ :=
    rowAtOrigin.targetFirst_anchor sourceRead
  have movingPoint :
      reference.movingParameterAt row Subdivision.Endpoint.first (word.get word.last) = rowAtOrigin.2.val.program 0 :=
    (reference.finish_eq_movingStart row (word.get word.last)).symm.trans
      ((congrArg (reference.parameterAt (bottomRightIndex row) Subdivision.Endpoint.last) word.get_last).trans
        ((reference.parameterAt_anchor (bottomRightIndex row) Subdivision.Endpoint.last).trans atAnchor.symm))
  have movingData : endpoint.data = anchor.data :=
    ReciprocalReflection.pointData_of_heq movingPoint endpoint anchor
      ((strip.movingColumn_data word.last).trans strip.bottomRightBoundary.1.property.2)
  exact movingData.trans radial.firstTarget_data

end Strip

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
