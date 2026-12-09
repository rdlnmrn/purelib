module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentBasisBoundary
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentBasisJoinErrors
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentBasisRequests
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentBasisSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentChartRequests
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentOwners
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentPaths
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Integration.Path.BoundaryRibbon
import Purelib.Integration.Path.IncrementArea
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Riemann.Integration.PreparedSubdivisionModelCore
import Purelib.Riemann.Normalization.InverseRootPolynomial
import Purelib.Riemann.Readings.PreparedObservationCoercivity
import Purelib.Riemann.RootContinuation.RootRadialBoundary
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentBasisPath
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

open Purelib

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentBasisBoundary

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentBasisSamples

open Purelib.Integration.Path

open Purelib.LinearAlgebra.Gaussian.Energy

open Purelib.Riemann.Normalization

open Purelib.Riemann.Readings

@[expose] public section

/-! Cached complete signed boundary data for the retained parent chart path. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentBasisBoundarySample

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Riemann.Normalization.InverseRootPolynomial (Gaussian Coordinate)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (ParameterEdge)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy (RegularBasisPolynomials)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisBounds (RegularBasisBounds)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisRequest (RegularBasisRequest)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartBasisRequest.AreaRequest.Evaluation (RequestedBasisEnergy)
open Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives (SourcePrimitive)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentBank (Bank)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentOwners (Owners)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentPaths (ComparedCells)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentChartRequests (ChartRequests ChartPlans)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentChartRequests.ChartPlans (EvaluationData)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentBasisRequests (BasisEnergyData)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentBasisJoinErrors (BasisJoinSample)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentBasisBoundary (chartFirstRoot chartLastRoot
  basisJoinedTrace)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentBasisPath (basisJoinedPath basisJoinedPath_total
  basisJoinedPath_trace)
open Purelib.Riemann.RootContinuation
open _root_.Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Riemann.Readings.PreparedObservationCoercivity (coefficientNormSq)

variable {genus count index depth readingIndex floor minimum : Nat} {curve :
  HyperellipticCurve genus}
  {differential : Differential genus} {collar :
    ReciprocalExteriorCollar.Data curve}
  {cap : ReciprocalInnerInverse.Data curve collar} {parent :
    Riemann.Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : PreparedPatch parent} {data :
    UniformReciprocalModels.Data patch count}
  {regular : RegularBounds.Data cap} {source :
    SourcePrimitive data index}
  {box : Geometry.Rational.Box} {capSample :
    Cap.Primitives.Sample cap differential index box}
  {target : Coordinate}
  {polynomials : RegularBasisPolynomials cap
    index box}

variable {edges : List ParameterEdge} {bank :
  Bank regular data edges} {owners :
  Owners bank}
  {requests : ChartRequests target floor owners}
    {plans : ChartPlans capSample minimum
    requests}
  {cells : ComparedCells source capSample depth bank}
    {evaluated : EvaluationData
    readingIndex plans cells}
  {energyTarget joinTarget : Coordinate} {energyFloor energyDepth :
    Nat}

set_option genInjectivity false in
/-- Cached homogeneous cell energy values, total energy and signed cell residual. -/
structure BasisEnergyTotals where
  /-- The cached signed homogeneous cell energy values in original retained cell order. -/
  values : List Gaussian
  /-- The cached total of all retained original signed cell energies. -/
  energy : Gaussian
  /-- The cached complete signed cell residual computed from the original retained totals. -/
  cellError : Gaussian

set_option genInjectivity false in
/-- Cached complete joined chart increment path, area summary and uncentered trace area. -/
structure BasisPathTrace where
  /-- The cached complete original joined chart increment path. -/
  path : List Gaussian
  /-- The cached total and area summary of that exact original joined path. -/
  summary : IncrementArea.Summary path
  /-- The cached complete original uncentered chart trace area. -/
  trace : Gaussian

set_option genInjectivity false in
/-- Cached root coordinate, coefficient-weighted primitive value and radial area at one spine endpoint. -/
structure BasisEndpoint where
  /-- The cached actual root coordinate of the original retained chart spine. -/
  root : Gaussian
  /-- The cached original coefficient-weighted primitive value at the actual root. -/
  value : Gaussian
  /-- The cached original radial area at the retained common energy depth. -/
  radial : Gaussian

set_option genInjectivity false in
/-- Root, weighted-primitive and radial-area readback laws for both retained spine endpoints. -/
structure BasisEndpointLaws (polynomials : RegularBasisPolynomials cap index box)
    (energyDepth : Nat) (plans : ChartPlans capSample minimum requests)
    (cells : ComparedCells source capSample depth bank)
    (evaluated : EvaluationData readingIndex plans cells)
    (coefficients : GaussianVector genus) (first last : BasisEndpoint) : Prop where
  /-- The first root cache reads the original retained chart bank. -/
  first_root : first.root = chartFirstRoot plans cells evaluated
  /-- The last root cache reads the original retained chart bank. -/
  last_root : last.root = chartLastRoot plans cells evaluated
  /-- The first value cache uses the original polynomial bank and retained first root. -/
  first_value : first.value = polynomials.value coefficients first.root
  /-- The last value cache uses the original polynomial bank and retained last root. -/
  last_value : last.value = polynomials.value coefficients last.root
  /-- The first radial cache is exactly the original primitive radial area at the actual first root. -/
  first_radial : first.radial = RootRadialGeometry.radialArea (polynomials.value coefficients) energyDepth first.root
  /-- The last radial cache is exactly the original primitive radial area at the actual last root. -/
  last_radial : last.radial = RootRadialGeometry.radialArea (polynomials.value coefficients) energyDepth last.root

set_option genInjectivity false in
/-- Energy, path, trace, residual and discrepancy laws for a retained basis boundary sample. -/
structure BasisBoundaryLaws
    (energies : BasisEnergyData (polynomials := polynomials) energyTarget energyFloor energyDepth
      plans cells evaluated)
    (coefficients : GaussianVector genus) {joinTarget : Coordinate}
    (totals : BasisEnergyTotals)
    (joins : BasisJoinSample polynomials coefficients energyDepth plans cells evaluated joinTarget)
    (chart : BasisPathTrace) (first last : BasisEndpoint) : Prop where
  /-- The energy value cache equals the actual original cell evaluations. -/
  values_eq : totals.values = BasisEnergyData.values coefficients plans cells evaluated energies
  /-- The energy cache is exactly the Gaussian sum of the retained original cell values. -/
  energy_eq : totals.energy = gaussianSum totals.values
  /-- The original energy total satisfies its homogeneous signed lower bound with the actual retained cell count. -/
  lower : -(coefficientNormSq coefficients * ((edges.length : Coordinate) * energyTarget)) ≤ totals.energy.im / 4
  /-- The path cache is exactly the original cell increments with every actual retained connector. -/
  path_eq : chart.path = ParentBasisPath.basisJoinedPath polynomials coefficients plans cells evaluated
  /-- The complete actual joined path total is its retained last primitive value minus the first. -/
  total_eq : chart.summary.total = last.value - first.value
  /-- The trace cache reads the actual original joined path with its retained initial value. -/
  trace_eq : chart.trace = IncrementArea.traceArea first.value chart.path
  /-- The residual cache equals the sum of the actual original per-cell boundary discrepancies. -/
  cell_error : totals.cellError =
    gaussianSum (BasisEnergyData.cellErrors coefficients plans cells evaluated energies)
  /-- The original complete energy-versus-boundary discrepancy is the retained cell residual minus the join total. -/
  discrepancy : totals.energy - (-chart.trace + last.radial - first.radial) = totals.cellError - joins.total

set_option genInjectivity false in
/-- Retained boundary data for the actual joined root-chart path. The cell residual is computed from cached totals,
never by reacquiring fan energies. -/
structure BasisBoundarySample
    (energies : BasisEnergyData (polynomials := polynomials) energyTarget energyFloor energyDepth
      plans cells evaluated)
    (coefficients : GaussianVector genus) (joinTarget : Coordinate)
      where
  /-- The cached signed cell energy values, total energy and signed cell residual. -/
  totals : BasisEnergyTotals
  /-- The actual previously certified original internal join defects and their retained total. -/
  joins : BasisJoinSample polynomials coefficients energyDepth plans cells evaluated joinTarget
  /-- The cached complete joined chart increment path, area summary and uncentered trace area. -/
  chart : BasisPathTrace
  /-- The cached initial root coordinate, weighted primitive value and radial area. -/
  first : BasisEndpoint
  /-- The cached final root coordinate, weighted primitive value and radial area. -/
  last : BasisEndpoint
  /-- Endpoint root, weighted-primitive and radial-area readback laws. -/
  endpointLaws : BasisEndpointLaws polynomials energyDepth plans cells evaluated coefficients first last
  /-- Energy, path, trace, residual and discrepancy laws for the retained boundary sample. -/
  laws : BasisBoundaryLaws energies coefficients totals joins chart first last

constructive_injectivity BasisBoundarySample

namespace BasisBoundarySample

section

variable {energies : BasisEnergyData (polynomials := polynomials) energyTarget energyFloor energyDepth
    plans cells evaluated}
  {coefficients : GaussianVector genus} {joinTarget : Coordinate}

/-- The cached signed homogeneous cell energy values in original retained cell order. -/
abbrev values (sample : BasisBoundarySample energies coefficients joinTarget) : List Gaussian :=
  sample.totals.values

/-- The cached total of all retained original signed cell energies. -/
abbrev energy (sample : BasisBoundarySample energies coefficients joinTarget) : Gaussian :=
  sample.totals.energy

/-- The cached complete signed cell residual computed from the original retained totals. -/
abbrev cellError (sample : BasisBoundarySample energies coefficients joinTarget) : Gaussian :=
  sample.totals.cellError

/-- The cached complete original joined chart increment path. -/
abbrev path (sample : BasisBoundarySample energies coefficients joinTarget) : List Gaussian :=
  sample.chart.path

/-- The cached total and area summary of that exact original joined path. -/
abbrev summary (sample : BasisBoundarySample energies coefficients joinTarget) :
    IncrementArea.Summary sample.path :=
  sample.chart.summary

/-- The cached complete original uncentered chart trace area. -/
abbrev trace (sample : BasisBoundarySample energies coefficients joinTarget) : Gaussian :=
  sample.chart.trace

/-- The cached actual first root coordinate of the original retained chart spine. -/
abbrev firstRoot (sample : BasisBoundarySample energies coefficients joinTarget) : Gaussian :=
  sample.first.root

/-- The cached actual last root coordinate of the original retained chart spine. -/
abbrev lastRoot (sample : BasisBoundarySample energies coefficients joinTarget) : Gaussian :=
  sample.last.root

/-- The cached original coefficient-weighted primitive value at the actual first root. -/
abbrev firstValue (sample : BasisBoundarySample energies coefficients joinTarget) : Gaussian :=
  sample.first.value

/-- The cached original coefficient-weighted primitive value at the actual last root. -/
abbrev lastValue (sample : BasisBoundarySample energies coefficients joinTarget) : Gaussian :=
  sample.last.value

/-- The cached original first radial area at the retained common energy depth. -/
abbrev firstRadial (sample : BasisBoundarySample energies coefficients joinTarget) : Gaussian :=
  sample.first.radial

/-- The cached original last radial area at the retained common energy depth. -/
abbrev lastRadial (sample : BasisBoundarySample energies coefficients joinTarget) : Gaussian :=
  sample.last.radial

/-- The energy value cache equals the actual original cell evaluations. -/
theorem values_eq (sample : BasisBoundarySample energies coefficients joinTarget) :
    sample.values = BasisEnergyData.values coefficients plans cells evaluated energies :=
  sample.laws.values_eq

/-- The energy cache is exactly the Gaussian sum of the retained original cell values. -/
theorem energy_eq (sample : BasisBoundarySample energies coefficients joinTarget) :
    sample.energy = gaussianSum sample.values :=
  sample.laws.energy_eq

/-- The original energy total satisfies its homogeneous signed lower bound with the actual retained cell count. -/
theorem lower (sample : BasisBoundarySample energies coefficients joinTarget) :
    -(coefficientNormSq coefficients * ((edges.length : Coordinate) * energyTarget)) ≤ sample.energy.im / 4 :=
  sample.laws.lower

/-- The path cache is exactly the original cell increments with every actual retained connector. -/
theorem path_eq (sample : BasisBoundarySample energies coefficients joinTarget) :
    sample.path = ParentBasisPath.basisJoinedPath polynomials coefficients plans cells evaluated :=
  sample.laws.path_eq

/-- The first root cache reads the original retained chart bank. -/
theorem first_root (sample : BasisBoundarySample energies coefficients joinTarget) :
    sample.firstRoot = chartFirstRoot plans cells evaluated :=
  sample.endpointLaws.first_root

/-- The last root cache reads the original retained chart bank. -/
theorem last_root (sample : BasisBoundarySample energies coefficients joinTarget) :
    sample.lastRoot = chartLastRoot plans cells evaluated :=
  sample.endpointLaws.last_root

/-- The first value cache uses the original polynomial bank and retained first root. -/
theorem first_value (sample : BasisBoundarySample energies coefficients joinTarget) :
    sample.firstValue = polynomials.value coefficients sample.firstRoot :=
  sample.endpointLaws.first_value

/-- The last value cache uses the original polynomial bank and retained last root. -/
theorem last_value (sample : BasisBoundarySample energies coefficients joinTarget) :
    sample.lastValue = polynomials.value coefficients sample.lastRoot :=
  sample.endpointLaws.last_value

/-- The complete actual joined path total is its retained last primitive value minus the first. -/
theorem total_eq (sample : BasisBoundarySample energies coefficients joinTarget) :
    sample.summary.total = sample.lastValue - sample.firstValue :=
  sample.laws.total_eq

/-- The first radial cache is exactly the original primitive radial area at the actual first root. -/
theorem first_radial (sample : BasisBoundarySample energies coefficients joinTarget) :
    sample.firstRadial =
      RootRadialGeometry.radialArea (polynomials.value coefficients) energyDepth sample.firstRoot :=
  sample.endpointLaws.first_radial

/-- The last radial cache is exactly the original primitive radial area at the actual last root. -/
theorem last_radial (sample : BasisBoundarySample energies coefficients joinTarget) :
    sample.lastRadial =
      RootRadialGeometry.radialArea (polynomials.value coefficients) energyDepth sample.lastRoot :=
  sample.endpointLaws.last_radial

/-- The trace cache reads the actual original joined path with its retained initial value. -/
theorem trace_eq (sample : BasisBoundarySample energies coefficients joinTarget) :
    sample.trace = IncrementArea.traceArea sample.firstValue sample.path :=
  sample.laws.trace_eq

/-- The residual cache equals the sum of the actual original per-cell boundary discrepancies. -/
theorem cell_error (sample : BasisBoundarySample energies coefficients joinTarget) :
    sample.cellError =
      gaussianSum (BasisEnergyData.cellErrors coefficients plans cells evaluated energies) :=
  sample.laws.cell_error

/-- The original complete energy-versus-boundary discrepancy is the retained cell residual minus the join total. -/
theorem discrepancy (sample : BasisBoundarySample energies coefficients joinTarget) :
    sample.energy - (-sample.trace + sample.lastRadial - sample.firstRadial) =
      sample.cellError - sample.joins.total :=
  sample.laws.discrepancy

end

/-- Consume the previously certified join sample and acquire each cell's homogeneous area once. All subsequent
comparisons use the retained totals. -/
def build (coefficients : GaussianVector genus)
    (energies : BasisEnergyData (polynomials := polynomials) energyTarget energyFloor energyDepth
      plans cells evaluated)
    (joins : BasisJoinSample polynomials coefficients energyDepth plans cells evaluated
      joinTarget) :
    BasisBoundarySample energies coefficients
      joinTarget := by
  let values := BasisEnergyData.values coefficients plans cells evaluated energies
  let energy := gaussianSum values
  let path := ParentBasisPath.basisJoinedPath polynomials coefficients plans cells evaluated
  let summary := IncrementArea.Summary.build path
  let firstRoot := chartFirstRoot plans cells evaluated
  let lastRoot := chartLastRoot plans cells evaluated
  let firstValue := polynomials.value coefficients firstRoot
  let lastValue := polynomials.value coefficients lastRoot
  have totalEq : summary.total = lastValue - firstValue :=
    summary.total_eq.trans (ParentBasisPath.basisJoinedPath_total polynomials coefficients plans cells evaluated)
  let firstRadial := RootRadialGeometry.radialArea (polynomials.value coefficients) energyDepth firstRoot
  let lastRadial := RootRadialGeometry.radialArea (polynomials.value coefficients) energyDepth lastRoot
  let trace := summary.area + BoundaryRibbon.area firstValue lastValue
  have traceEq : trace = IncrementArea.traceArea firstValue path := by
    rw [IncrementArea.traceArea_eq, ← summary.area_eq, ← summary.total_eq, totalEq,
      BoundaryRibbon.area_sub_self_right]
  have identity : energy - (-trace + lastRadial - firstRadial) =
      gaussianSum (BasisEnergyData.cellErrors coefficients plans cells evaluated
        energies) - joins.total := by
    rw [traceEq, joins.total_eq, joins.errors_eq]
    change gaussianSum (BasisEnergyData.values coefficients plans cells evaluated
      energies) -
      (-IncrementArea.traceArea (polynomials.value coefficients (chartFirstRoot plans cells
        evaluated))
        (ParentBasisPath.basisJoinedPath polynomials coefficients plans cells evaluated) + _ - _) = _
    rw [ParentBasisPath.basisJoinedPath_trace]
    exact BasisEnergyData.boundary_identity coefficients plans cells evaluated energies
  let cellError := energy - (-trace + lastRadial - firstRadial) + joins.total
  have cellEq : cellError = gaussianSum (BasisEnergyData.cellErrors coefficients plans
    cells evaluated energies) := by
    dsimp only [cellError]
    rw [identity]
    ring1
  exact ⟨⟨values, energy, cellError⟩, joins, ⟨path, summary, trace⟩,
    ⟨firstRoot, firstValue, firstRadial⟩, ⟨lastRoot, lastValue, lastRadial⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, BasisEnergyData.lower coefficients plans cells evaluated energies,
      rfl, totalEq, traceEq, cellEq, by dsimp only [cellError]; ring1⟩⟩

end BasisBoundarySample
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentBasisBoundarySample
