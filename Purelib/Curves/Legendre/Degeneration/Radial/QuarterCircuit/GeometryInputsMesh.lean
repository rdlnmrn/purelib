module

public import Purelib.Curves.Legendre.Degeneration.Radial.QuarterCircuit.Inputs
public import Purelib.Curves.Legendre.Degeneration.Radial.QuarterPayment.RegularCrops
public import Purelib.Curves.Legendre.Degeneration.Radial.QuarterPayment.PaymentProgramme
public import Purelib.Curves.Legendre.Degeneration.Radial.QuarterPayment.Crops

open Purelib.Roots.Coherent

/-! # Source assembly and certified gap preparation on a geometric execution -/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel

namespace Steps.Acquisition.Quarter.Circuit.GeometryInputs.Execution

open Purelib
open Circuit.Execution
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Legendre.Periods
open Purelib.Curves.Legendre.Periods.Jets
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Curves.Hyperelliptic.Meshes

variable {site : Fin 2} {parameter : Canonical} {circuit : Transport.Circuit site parameter}
variable {data : (index : Fin 6) →
  Waist.Differential.Bounds.Data site parameter (Specification.Table.forms parameter index)}
variable {row : Fin 6} {inputs : GeometryInputs circuit data row}
variable {sourceFactories : FineInputs.SourceFactories circuit}
variable (execution : inputs.Execution sourceFactories)
variable {frame : Paths.Frame parameter} {basis : Differential 1}
variable {modelCount floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {sourcePath : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {sourceTargets : CellEndpoints.Targets sourcePath stage}
variable {branches : BranchIsolation.Data (Fibre.frameCurve frame)}
variable {higher : 1 < (Fibre.frameCurve frame).polynomial.natDegree}
variable {base : FramedPuncturedGrid (Fibre.frameCurve frame) branches higher}
variable (original : LiftedPuncturedGrid base)

/-- Source families on this actual retained geometric execution. -/
@[expose] def SourceData := Cache.Sources (frame := frame) (basis := basis) (modelCount := modelCount)
  (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets) execution.paid

/-- The original mesh word on the given geometric execution and source families. -/
@[expose] def Word (sourceData : SourceData (frame := frame) (basis := basis) (modelCount := modelCount)
    (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets) execution) :=
  Cache.Sources.MeshWord (circuit := circuit) (firstInput := .inr inputs.first)
    (sourceOwner := inputs.sourceOwner execution.source)
    (agreement := inputs.sourceAgreement sourceFactories execution.source)
    (initial := execution.initial) (secondInput := .inr inputs.second) (thirdInput := .inr inputs.third)
    (fourthInput := .inr inputs.fourth) (frame := frame) (basis := basis) (modelCount := modelCount)
    (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets)
    (execution := execution.paid) (sources := sourceData) (original := original)

/-- Physical crops and their certified paid gaps on these original source and mesh owners.

The gap preparation retains the same crop value and compares its genuine closed-gap cache
with the original source programme. -/
@[expose] def CroppedGaps (sourceData : SourceData (frame := frame) (basis := basis) (modelCount := modelCount)
    (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets) execution)
    (word : Word execution original sourceData) (cropTarget : Rational) (cropPositive : 0 < cropTarget)
    (requested : Rational) (positive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (zero : basis.exponent = 0) (sourceRow : Jets.Source.Row) :=
  Cache.Sources.MeshWord.ValueZeroCroppedGapData (circuit := circuit) (firstFine := inputs.first)
    (sourceOwner := inputs.sourceOwner execution.source)
    (agreement := inputs.sourceAgreement sourceFactories execution.source)
    (initial := execution.initial) (secondFine := inputs.second) (thirdFine := inputs.third)
    (fourthFine := inputs.fourth) (frame := frame) (basis := basis) (modelCount := modelCount)
    (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets) (execution := execution.paid)
    (original := original) sourceData word cropTarget cropPositive requested positive
    sourceMinimum requestMinimum zero sourceRow

section

open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Roots.Coherent.CoherentRoot.StateCache (Entry)
open Purelib.Curves.Hyperelliptic.RootContinuation

attribute [local irreducible]
  Purelib.Curves.Legendre.Paths.polynomial
  Purelib.Curves.Hyperelliptic.Integration.UniformPrimitiveNeighborhoods.Bounds.PreparedSeed.neighborhood
  Purelib.Geometry.Rational.Box.Square.Centered.BoxTransport.centeredBox
  Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval DensePolynomial.normalize DensePolynomial.scale DensePolynomial.add

/-- The retained source, mesh and original crop/gap preparation on one geometric execution.

This structure keeps the actual source family and mesh word used by the crop and
certified gap construction, including its closing or empty branch. -/
structure GapData (cropTarget : Rational) (cropPositive : 0 < cropTarget)
    (requested : Rational) (positive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (zero : basis.exponent = 0) (sourceRow : Jets.Source.Row) where
  /-- The retained source families on this geometric execution. -/
  sourceData : SourceData (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor)
    (sheet := sheet) (sourceTargets := sourceTargets) execution
  /-- The retained original mesh word built on these source families. -/
  word : Word execution original sourceData
  /-- The retained physical crops and certified value-zero gap preparation on this mesh word. -/
  croppedGaps : CroppedGaps execution original sourceData word cropTarget cropPositive requested positive
    sourceMinimum requestMinimum zero sourceRow

end

/-- Construct one original mesh and its certified crop/gap preparation on the given geometric execution.

The execution supplies the original source, initial realization and circuit cache. The
construction builds one source family and mesh on those values and selects the crop and
comparison stages before their observations. -/
def prepareGapData (cropTarget : Rational) (cropPositive : 0 < cropTarget)
    (requested : Rational) (positive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (zero : basis.exponent = 0) (sourceRow : Jets.Source.Row) :
    GapData (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor) (sheet := sheet)
      (sourceTargets := sourceTargets) execution original cropTarget cropPositive requested positive
      sourceMinimum requestMinimum zero sourceRow :=
  let sourceData : SourceData (frame := frame) (basis := basis) (modelCount := modelCount)
      (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets) execution :=
    Cache.Sources.build (frame := frame) (basis := basis) (modelCount := modelCount)
      (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets) execution.paid
  let word : Word execution original sourceData := Cache.Sources.meshWord execution.paid sourceData original
  let paid : CroppedGaps execution original sourceData word cropTarget cropPositive requested positive
      sourceMinimum requestMinimum zero sourceRow :=
    Cache.Sources.MeshWord.prepareValueZeroCroppedGapData (circuit := circuit) (firstFine := inputs.first)
      (sourceOwner := inputs.sourceOwner execution.source)
      (agreement := inputs.sourceAgreement sourceFactories execution.source)
      (initial := execution.initial) (secondFine := inputs.second) (thirdFine := inputs.third)
      (fourthFine := inputs.fourth) (frame := frame) (basis := basis) (modelCount := modelCount)
      (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets) (execution := execution.paid)
      (original := original) sourceData word cropTarget cropPositive requested positive
      sourceMinimum requestMinimum zero sourceRow
  ⟨sourceData, word, paid⟩

end Steps.Acquisition.Quarter.Circuit.GeometryInputs.Execution

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel

end
