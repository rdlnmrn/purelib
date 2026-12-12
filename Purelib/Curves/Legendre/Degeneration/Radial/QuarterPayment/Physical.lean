module

public import Purelib.Curves.Legendre.Degeneration.Radial.QuarterPayment.PaymentProgramme
public import Purelib.Curves.Legendre.Degeneration.Radial.QuarterPayment.Gaps
import Purelib.Curves.Legendre.Degeneration.Radial.QuarterPayment.ProgrammeCore

/-! # Physical integrals on the retained circuit crop word -/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel

namespace Steps.Acquisition.Quarter.Circuit.Execution.Cache.Sources.MeshWord

open Purelib
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Legendre.Periods
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Curves.Hyperelliptic.Meshes

variable {site : Fin 2} {parameter : Canonical} {circuit : Transport.Circuit site parameter}
variable {firstFine : Input.Fine circuit.first}
variable {sourceOwner : OwnerAt site parameter .first (of_decide_eq_true rfl)
  firstFine.numerical.initial.lowerEndpoint}
variable {agreement : InitialAgreement firstFine.numerical.initial.lowerEndpoint firstFine.numerical.initial.source
  sourceOwner}
variable {initial : Input.Realization (.inr firstFine) sourceOwner agreement}
variable {secondFine : Input.Fine circuit.second} {thirdFine : Input.Fine circuit.third}
variable {fourthFine : Input.Fine circuit.fourth}
variable {execution : Cache initial (.inr secondFine) (.inr thirdFine) (.inr fourthFine)}
variable {frame : Paths.Frame parameter} {basis : Differential 1}
variable {modelCount floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {sourcePath : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {sourceTargets : CellEndpoints.Targets sourcePath stage}
variable (sources : Sources (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor)
  (sheet := sheet) (sourceTargets := sourceTargets) execution)
variable {branches : BranchIsolation.Data (Fibre.frameCurve frame)}
variable {higher : 1 < (Fibre.frameCurve frame).polynomial.natDegree}
variable {base : FramedPuncturedGrid (Fibre.frameCurve frame) branches higher}
variable {original : LiftedPuncturedGrid base}
variable (mesh : MeshWord execution sources original)

/-- Read the ordered physical increment sum from the original paid crop bank. -/
def ValueZeroGapData.physicalValue (requested : Rational) (positive : 0 < requested)
    (sourceMinimum requestMinimum : Nat)
    (data : ValueZeroGapData sources mesh requested positive sourceMinimum requestMinimum) : Canonical :=
  data.1.2.2.physicalValue mesh.assembled.val.covered data.1.2.1.val (requested / 4)
    (FaceBank.ValueZeroProgrammePreparation.sharePositive requested positive) sourceMinimum requestMinimum

/-- The physical increment sum meets the requested comparison with its circuit programme.

The gap preparation uses a quarter of the requested tolerance. Its actual
ordered gap sum, including the closing contribution, mediates the comparison
at the original selected programme stage.
-/
theorem ValueZeroGapData.physical_programme_lt (requested : Rational) (positive : 0 < requested)
    (sourceMinimum requestMinimum : Nat)
    (data : ValueZeroGapData sources mesh (requested / 4)
      (FaceBank.ValueZeroProgrammePreparation.sharePositive requested positive) sourceMinimum requestMinimum) :
    let sharePositive := FaceBank.ValueZeroProgrammePreparation.sharePositive requested positive
    Norm.Basic.normSq (data.physicalValue sources mesh (requested / 4) sharePositive sourceMinimum requestMinimum -
      ((valueZeroProgramme sources mesh).model (data.1.selectedStage sources mesh ((requested / 4) / 4)
        (FaceBank.ValueZeroProgrammePreparation.sharePositive (requested / 4) sharePositive)
        sourceMinimum requestMinimum)).integralSample) < requested := by
  let sharePositive := FaceBank.ValueZeroProgrammePreparation.sharePositive requested positive
  have result := data.2.physical_programme_lt mesh.assembled.val.covered data.1.2.1.val
    requested positive sourceMinimum requestMinimum data.1.2.2 mesh.assembled.val.geometry.chain mesh.roots.val
  exact result

/-- The physical increment sum meets the requested comparison with the retained source integral.

The original paid bank supplies the source reading at the selected stage.
Its programme readback proves the comparison using that retained source.
-/
theorem ValueZeroGapData.physical_source_lt (requested : Rational) (positive : 0 < requested)
    (sourceMinimum requestMinimum : Nat)
    (data : ValueZeroGapData sources mesh (requested / 4)
      (FaceBank.ValueZeroProgrammePreparation.sharePositive requested positive) sourceMinimum requestMinimum)
    (row : Jets.Source.Row) :
    let sharePositive := FaceBank.ValueZeroProgrammePreparation.sharePositive requested positive
    Norm.Basic.normSq (data.physicalValue sources mesh (requested / 4) sharePositive sourceMinimum requestMinimum -
      data.1.sourceValue sources mesh ((requested / 4) / 4)
        (FaceBank.ValueZeroProgrammePreparation.sharePositive (requested / 4) sharePositive)
        sourceMinimum requestMinimum row) < requested := by
  let sharePositive := FaceBank.ValueZeroProgrammePreparation.sharePositive requested positive
  let physical := data.physicalValue sources mesh (requested / 4) sharePositive sourceMinimum requestMinimum
  have sourceEq := data.1.source_readback sources mesh ((requested / 4) / 4)
    (FaceBank.ValueZeroProgrammePreparation.sharePositive (requested / 4) sharePositive)
    sourceMinimum requestMinimum row
  have bound := data.physical_programme_lt sources mesh requested positive sourceMinimum requestMinimum
  exact (congrArg (fun sample : Canonical => Norm.Basic.normSq (physical - sample) < requested) sourceEq).mpr bound

end Steps.Acquisition.Quarter.Circuit.Execution.Cache.Sources.MeshWord

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel

end
