module

public import Purelib.Curves.Legendre.Degeneration.Radial.QuarterPayment.ProgrammeCore
public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Face.Joins

/-! # Retained endpoint banks and closed joins on a paid circuit programme -/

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

/-- Index both endpoint readings of every original paid crop occurrence. -/
def ValueZeroPaid.endpointBank (requested : Rational) (positive : 0 < requested)
    (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroPaid sources mesh requested positive sourceMinimum requestMinimum) :=
  FaceBank.ValueZeroProgrammePreparation.endpointBank mesh.assembled.val.covered paid.2.1.val
    requested positive sourceMinimum requestMinimum paid.2.2

/-- Construct the original ordered joins on this circuit's retained paid crop requests. -/
def ValueZeroPaid.closedJoins (requested : Rational) (positive : 0 < requested)
    (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroPaid sources mesh requested positive sourceMinimum requestMinimum) :=
  FaceBank.ValueZeroProgrammePreparation.closedJoins mesh.assembled.val.covered paid.2.1.val
    requested positive sourceMinimum requestMinimum paid.2.2 mesh.assembled.val.geometry.chain mesh.roots.val

end Steps.Acquisition.Quarter.Circuit.Execution.Cache.Sources.MeshWord

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel

end
