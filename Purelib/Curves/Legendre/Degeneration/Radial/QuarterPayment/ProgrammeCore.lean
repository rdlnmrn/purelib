module

public import Purelib.Curves.Legendre.Degeneration.Radial.QuarterPayment.RegularCrops
public import Purelib.Curves.Legendre.Periods.Jets.Source.Path.Covered.Programs
public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Face.Joins

/-! # A progressive source programme on the retained circuit mesh

The ordered covered parents and centered chain come from the given circuit
mesh. The programme uses its original source target path at each requested
stage; it does not identify that path with the centered chain's path.
-/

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

/-- Prepare the same covered circuit parents at one stage on the original target path. -/
@[expose] def programmeSource (index : Nat) :
    PreparedParents mesh.assembled.val.covered floor (CellEndpoints.Targets.build sourcePath index) :=
  prepareCovered mesh.assembled.val.covered floor (CellEndpoints.Targets.build sourcePath index)

/-- Construct the value-zero programme on the actual ordered circuit geometry.

Each model uses the original covered-parent preparation rule and this mesh's
centered chain. Independent callback invocations remain separate executions.
-/
@[expose] def valueZeroProgramme : RefinementProgram :=
  PreparedParents.program mesh.assembled.val.covered mesh.assembled.val.geometry.chain
    (programmeSource sources mesh) 0

/-- The actual programme model reads its original stage-specific source cells. -/
theorem valueZeroProgramme_model (index : Nat) :
    (valueZeroProgramme sources mesh).model index =
      PreparedParents.model mesh.assembled.val.covered mesh.assembled.val.geometry.chain
        (fun stage => prepareCovered mesh.assembled.val.covered floor
          (CellEndpoints.Targets.build sourcePath stage)) 0 index := by
  exact PreparedParents.program_model _ _ _ _ _

/-- The selected circuit source and fresh face bank on its original crop geometry. -/
@[expose] def ValueZeroPaid (requested : Rational) (positive : 0 < requested)
    (sourceMinimum requestMinimum : Nat) : Type _ :=
  let assembled := mesh.assembled
  let route := mesh.route.val
  let fine := route.retained.value
  (occurrences : {value : DependentProduct assembled.val.geometry.parents (fun index =>
      ParentOccurrence (frame := frame) (basis := basis) (count := modelCount) (floor := floor)
        (sheet := sheet) (targets := sourceTargets)
        (assembled.val.geometry.parents[index.val]'index.isLt)) //
    value = physicalOccurrences sources assembled}) ×
  (domains : {value : FaceDomainBank fine.frames fine.fineBase.faces.regulars //
    value = FaceDomainBank.build fine.frames fine.fineBase.faces.regulars}) ×
  FaceBank.ValueZeroProgrammePreparation
    (located := route.located.value) (classified := route.classified.value)
    (regular := route.regular.value) (occurrences := occurrences.val)
    assembled.val.covered domains.val requested positive sourceMinimum requestMinimum

/-- Prepare paid source and crop readings on the given circuit crop owners.

The occurrence and face-domain banks come from the given cropped word. The
new controlled requests and readings use those exact retained banks.
-/
def prepareValueZeroPaid {cropTarget : Rational} {cropPositive : 0 < cropTarget}
    (cropped : Cropped sources mesh cropTarget cropPositive)
    (requested : Rational) (positive : 0 < requested) (sourceMinimum requestMinimum : Nat) :
    ValueZeroPaid sources mesh requested positive sourceMinimum requestMinimum :=
  let assembled := mesh.assembled
  let route := mesh.route.val
  let occurrences := cropped.2.1
  let domains := cropped.2.2.2.1
  let paid := RegularCrops.FaceBank.prepareValueZeroProgramme
    (located := route.located.value) (classified := route.classified.value)
    (regular := route.regular.value) (occurrences := occurrences.val)
    assembled.val.covered domains.val requested positive sourceMinimum requestMinimum
  ⟨occurrences, domains, paid⟩

/-- Read the face integral from the given circuit's retained fresh bank. -/
def ValueZeroPaid.faceValue (requested : Rational) (positive : 0 < requested)
    (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroPaid sources mesh requested positive sourceMinimum requestMinimum) : Canonical :=
  FaceBank.ValueZeroProgrammePreparation.faceValue mesh.assembled.val.covered paid.2.1.val
    requested positive sourceMinimum requestMinimum paid.2.2

/-- Read the value-zero integral from the given circuit's retained source bank. -/
def ValueZeroPaid.sourceValue (requested : Rational) (positive : 0 < requested)
    (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroPaid sources mesh requested positive sourceMinimum requestMinimum)
    (row : Jets.Source.Row) : Canonical :=
  FaceBank.ValueZeroProgrammePreparation.sourceValue mesh.assembled.val.covered paid.2.1.val
    requested positive sourceMinimum requestMinimum paid.2.2 row

/-- The retained circuit face and source readings meet the requested tolerance. -/
theorem ValueZeroPaid.source_error_lt (requested : Rational) (positive : 0 < requested)
    (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroPaid sources mesh requested positive sourceMinimum requestMinimum)
    (zero : basis.exponent = 0) (row : Jets.Source.Row) :
    Norm.Basic.normSq (paid.faceValue sources mesh requested positive sourceMinimum requestMinimum -
      paid.sourceValue sources mesh requested positive sourceMinimum requestMinimum row) < requested :=
  FaceBank.ValueZeroProgrammePreparation.scalar_error_lt mesh.assembled.val.covered paid.2.1.val zero
    mesh.assembled.val.geometry.chain requested positive sourceMinimum requestMinimum paid.2.2 row

/-- Read the selected programme stage from the given circuit preparation. -/
@[expose] def ValueZeroPaid.selectedStage (requested : Rational) (positive : 0 < requested)
    (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroPaid sources mesh requested positive sourceMinimum requestMinimum) : Nat :=
  paid.2.2.1.val.stage

/-- The retained source scalar equals the selected circuit programme sample.

The scalar readback identifies the retained source with the programme model.
An independent execution of its preparation callback remains separate.
-/
theorem ValueZeroPaid.source_readback (requested : Rational) (positive : 0 < requested)
    (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroPaid sources mesh requested positive sourceMinimum requestMinimum)
    (row : Jets.Source.Row) :
    paid.sourceValue sources mesh requested positive sourceMinimum requestMinimum row =
      ((valueZeroProgramme sources mesh).model
        (paid.selectedStage sources mesh requested positive sourceMinimum requestMinimum)).integralSample := by
  have readback := FaceBank.ValueZeroProgrammePreparation.scalar_programme_readback
    mesh.assembled.val.covered paid.2.1.val mesh.assembled.val.geometry.chain
    requested positive sourceMinimum requestMinimum paid.2.2 row
  rw [valueZeroProgramme_model, ← PreparedParents.program_model]
  exact readback

/-- The retained circuit face reading meets the selected programme sample. -/
theorem ValueZeroPaid.programme_error_lt (requested : Rational) (positive : 0 < requested)
    (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroPaid sources mesh requested positive sourceMinimum requestMinimum)
    (zero : basis.exponent = 0) (row : Jets.Source.Row) :
    Norm.Basic.normSq (paid.faceValue sources mesh requested positive sourceMinimum requestMinimum -
      ((valueZeroProgramme sources mesh).model
        (paid.selectedStage sources mesh requested positive sourceMinimum requestMinimum)).integralSample) <
        requested := by
  rw [← paid.source_readback sources mesh requested positive sourceMinimum requestMinimum row]
  exact paid.source_error_lt sources mesh requested positive sourceMinimum requestMinimum zero row

end Steps.Acquisition.Quarter.Circuit.Execution.Cache.Sources.MeshWord

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel

end
