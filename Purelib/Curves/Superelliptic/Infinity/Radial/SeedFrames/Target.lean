module

public import Purelib.Curves.Superelliptic.Infinity.Radial
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters.Homotopy.Circuit
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves.Trace
import Purelib.RootIsolation.Power.Frame.Preparation.Budget

/-! # The original radial seed at the first target row -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial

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
  {payments : SourcePayments saved initial requested}

/-- Evaluating a column on the last entry of an equal clock word preserves its complete saved data. -/
private theorem column_last_data {radial : Radial payments} {depth : Nat} {parameter : Subdivision.Endpoint → Canonical}
    (column : Column radial.budget depth parameter) {first last : ClockWord depth} (same : first = last) :
    (column first first.last).data = (column last last.last).data := by
  cases same
  rfl

/-- The actual first target row retains the original prepared seed at the radial base.

Its saved column and whole indexed word recover the same complete
numerical point and original fibre.
-/
public theorem firstTarget_data (radial : Radial payments) :
    let index : Fin saved.sources.keys.length := ⟨0, saved.sources.keys_positive⟩
    (radial.perimeter.rows.get index).targetFirstFibre.data = (radial.first.get index).data := by
  let index : Fin saved.sources.keys.length := ⟨0, saved.sources.keys_positive⟩
  let rowAtOrigin := radial.perimeter.rows.get index
  let origin := radial.first.get index
  let anchor := rowAtOrigin.targetFirstFibre
  let radialWord := radial.perimeter.word
  let left := radial.perimeter.columns.get index
  have sourceRead : ReciprocalReflection.sourceAt index = saved.occurrences.firstSource := Fin.ext rfl
  let moves := (radial.perimeter.moves.get index).val
  have gridWord : moves.original.word = radialWord :=
    (congrArg FibreGrid.word moves.original_eq).trans (radial.perimeter.grids.get index).property
  have anchorData : anchor.data = (left radialWord radialWord.last).data :=
    rowAtOrigin.targetFirstFibre_data.trans (column_last_data left gridWord)
  have basePoint :
      radial.reflection.point (ReciprocalReflection.sourceAt index) 0 (radialWord.get radialWord.last).parameter =
        ((saved.occurrences.get (ReciprocalReflection.sourceAt index)).point 0)⁻¹ := by
    let mix := (radialWord.get radialWord.last).parameter
    exact (congrArg (fun source => radial.reflection.point source 0 mix) sourceRead).trans
      ((radial.reflection.base_fixed mix).trans (congrArg (fun value : Canonical => value⁻¹)
        (radial.reflection.base_eq.trans (congrArg (fun source => (saved.occurrences.get source).point 0)
          sourceRead.symm))))
  have baseFibre : HEq (left radialWord radialWord.last) origin :=
    (heq_of_eq (congrArg (fun column => column radialWord radialWord.last)
      (radial.perimeter.columns_eq index))).trans ((radial.perimeter.cached.get index).base_data rfl radialWord.last)
  have baseData : (left radialWord radialWord.last).data = origin.data :=
    ReciprocalReflection.pointData_of_heq basePoint _ origin baseFibre
  exact anchorData.trans baseData

end BoundaryGrid.SourcePayments.Radial
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
