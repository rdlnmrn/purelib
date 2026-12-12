module

public import Purelib.Curves.Legendre.Degeneration.Radial.QuarterPayment.Retention

/-! # Prepare the original crops and their retained gap cache -/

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

/-- The original crops and certified value-zero gap data on the same circuit mesh. -/
@[expose] def ValueZeroCroppedGapData (cropTarget : Rational) (cropPositive : 0 < cropTarget)
    (requested : Rational) (positive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (zero : basis.exponent = 0) (row : Jets.Source.Row) : Type _ :=
  (crops : Cropped sources mesh cropTarget cropPositive) ×
    { paid : ValueZeroGapData sources mesh requested positive sourceMinimum requestMinimum //
      paid = prepareValueZeroGapData sources mesh crops requested positive sourceMinimum requestMinimum zero row }

/-- Construct the physical crops and one certified gap cache on the supplied original mesh.

The crop target and the requested comparison are independent.  Both stages
consume the same supplied source and mesh owners, while the gap preparation
selects its own source, request and face stages before their observations.
-/
def prepareValueZeroCroppedGapData (cropTarget : Rational) (cropPositive : 0 < cropTarget)
    (requested : Rational) (positive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (zero : basis.exponent = 0) (row : Jets.Source.Row) :
    ValueZeroCroppedGapData sources mesh cropTarget cropPositive requested positive sourceMinimum requestMinimum
      zero row :=
  let crops := cropped sources mesh cropTarget cropPositive
  let paid := prepareValueZeroGapData sources mesh crops requested positive sourceMinimum requestMinimum zero row
  ⟨crops, ⟨paid, rfl⟩⟩

end Steps.Acquisition.Quarter.Circuit.Execution.Cache.Sources.MeshWord

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel

end
