module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Movement.Sources
import Purelib.Data.Vector.Dependent

/-! # Repay every retained native signed source word at one common observation stage -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation
open BoundaryPreparation.FrameSources
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open ComponentSampling.PaidVertices (NativeMovement nativeMovementTolerance prepareNativeMovementReserve)
open Purelib.Data.Rat.Fraction (Rational)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace SourcePayments

variable {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

set_option cleanup.letToHave false in
/-- Pay one strict error reserve for each exact saved signed source word and incoming sheet.

The input bank already retains each native comparison. One structural
source and sheet materialization pays the same original named comparisons
at the requested tolerance and retains the resulting entire trace proof.
-/
public def prepareNativeMovementBank
    (held : SourcePayments.WithChords saved initial requested) (reserve : Rational) (positive : 0 < reserve) :
    NativeMovementBank held.1 reserve :=
  DependentVector.ofFn fun source =>
    DependentVector.ofFn fun seed =>
      prepareSourceMovement held source seed reserve positive

namespace NativeMovementBank

variable {payments : SourcePayments saved initial requested} {reserve : Rational}

/-- The maximum of the actual paid stages in one original signed source row. -/
private def rowStage (source : Fin saved.sources.positions.length)
    (row : DependentVector (fun seed => SourceMovement payments source seed reserve)) : Nat :=
  row.maximum fun _ entry => entry.floor

/-- The common stage is the maximum of the actual original signed-source and incoming-sheet requests. -/
public def stage (bank : NativeMovementBank payments reserve) : Nat :=
  bank.maximum rowStage

set_option cleanup.letToHave false in
/-- Every original source and sheet uses a stage at most the common stage of its saved requests. -/
public theorem source_le_stage (bank : NativeMovementBank payments reserve)
    (source : Fin saved.sources.positions.length) (seed : Fin sheets) :
    ((bank.get source).get seed).floor ≤ bank.stage := by
  have one : ((bank.get source).get seed).floor ≤ rowStage source (bank.get source) :=
    DependentVector.get_le_maximum (fun _ entry => entry.floor) (bank.get source) seed
  exact one.trans (DependentVector.get_le_maximum rowStage bank source)

end NativeMovementBank
end SourcePayments
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
