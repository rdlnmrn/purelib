module

public import Purelib.Curves.Legendre.Degeneration.Radial.QuarterPayment.Gaps
import Purelib.Curves.Legendre.Degeneration.Radial.QuarterPayment.ProgrammeCore

/-! # Compare retained circuit gaps to the exact original programme -/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel

namespace Steps.Acquisition.Quarter.Circuit.Execution.Cache.Sources.MeshWord

open Purelib
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Legendre.Periods
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.List (DependentProduct)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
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

attribute [local irreducible] FaceBank.ValueZeroProgrammePreparation.gapValue
  FaceBank.ValueZeroProgrammePreparation.sourceValue FaceBank.ValueZeroProgrammePreparation.faceValue
  FaceBank.ValueZeroProgrammePreparation.physicalValue FaceBank.valueZeroIntegral in
/-- The actual circuit gap total meets its selected original programme sample.

The supplied preparation was selected at one quarter of the requested target.
It retains the same controlled crops, face bank, source stage and original
ordered joins, including the literal closing gap or empty-root witness.
-/
theorem ValueZeroPaid.gap_programme_lt (requested : Rational) (positive : 0 < requested)
    (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroPaid sources mesh (requested / 4)
      (FaceBank.ValueZeroProgrammePreparation.sharePositive requested positive) sourceMinimum requestMinimum)
    (zero : basis.exponent = 0) (row : Jets.Source.Row) :
    Norm.Basic.normSq (paid.gapValue sources mesh (requested / 4)
      (FaceBank.ValueZeroProgrammePreparation.sharePositive requested positive) sourceMinimum requestMinimum -
      ((valueZeroProgramme sources mesh).model (paid.selectedStage sources mesh (requested / 4)
        (FaceBank.ValueZeroProgrammePreparation.sharePositive requested positive)
          sourceMinimum requestMinimum)).integralSample) <
          requested := by
  have result := FaceBank.ValueZeroProgrammePreparation.gap_programme_total_lt
    mesh.assembled.val.covered paid.2.1.val requested positive sourceMinimum requestMinimum paid.2.2 zero row
    mesh.assembled.val.geometry.chain mesh.roots.val
  exact result

attribute [local irreducible] FaceBank.ValueZeroProgrammePreparation.gapValue
  FaceBank.ValueZeroProgrammePreparation.sourceValue FaceBank.ValueZeroProgrammePreparation.faceValue
  FaceBank.ValueZeroProgrammePreparation.physicalValue FaceBank.valueZeroIntegral in
/-- The retained gap sum meets the selected original circuit programme sample. -/
theorem ValueZeroGapData.programme_lt (requested : Rational) (positive : 0 < requested)
    (sourceMinimum requestMinimum : Nat)
    (data : ValueZeroGapData sources mesh requested positive sourceMinimum requestMinimum) :
    Norm.Basic.normSq (data.gap sources mesh requested positive sourceMinimum requestMinimum -
      ((valueZeroProgramme sources mesh).model (data.1.selectedStage sources mesh (requested / 4)
        (FaceBank.ValueZeroProgrammePreparation.sharePositive requested positive)
        sourceMinimum requestMinimum)).integralSample) < requested := by
  have eq := data.2.total_eq_gaps mesh.assembled.val.covered data.1.2.1.val requested positive
    sourceMinimum requestMinimum data.1.2.2 mesh.assembled.val.geometry.chain mesh.roots.val
  have result := data.2.programme_lt mesh.assembled.val.covered data.1.2.1.val requested positive
    sourceMinimum requestMinimum data.1.2.2 mesh.assembled.val.geometry.chain mesh.roots.val
  exact (congrArg (fun total : Canonical =>
    Norm.Basic.normSq (total - ((valueZeroProgramme sources mesh).model (data.1.selectedStage sources mesh
      (requested / 4) (FaceBank.ValueZeroProgrammePreparation.sharePositive requested positive)
      sourceMinimum requestMinimum)).integralSample) < requested) eq).mpr result

end Steps.Acquisition.Quarter.Circuit.Execution.Cache.Sources.MeshWord

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel

end
