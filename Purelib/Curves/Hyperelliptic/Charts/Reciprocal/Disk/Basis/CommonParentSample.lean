module

public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartInside
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartTraces.Construction
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonEndpointValues
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentReadings
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentBoundary
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonRibbons
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonTraceReadback
import Purelib.Data.Gaussian.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartEnergy
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartPaths
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonConnectedPaths
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonConnectorBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonEnergyPreparation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonEnergySamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedBasisBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Integration.Path.Dyadic.RadialTriangles
import Purelib.Integration.Path.HomogeneousTraceConnection
import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Approximation.InverseRootPolynomial
import Init.Prelude
import Mathlib.Order.Defs.PartialOrder
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonArcRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartBudget
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonConnectorBudget
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonDepthRequest
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Path.Gaussian.IncrementArea
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartReadings
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartSchedule
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCoordinateRequest
import Purelib.Geometry.Path.Gaussian.BoundaryRibbon
import Mathlib.Algebra.Ring.Defs

meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

public section

open Purelib.Curves

open Purelib.Data

open Purelib.Geometry

open Purelib.Integration

open Purelib

open Purelib.Curves.Hyperelliptic

/- One paid homogeneous trace on the literal connected common-parent path. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentTrace

variable {genus count : Nat} {curve : Basic.HyperellipticCurve genus} {differential :
  Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch parent} {data :
    UniformReciprocalModels.Data patch count}
  {cover : UniformReciprocalCover.Cover data} {covers :
    SourceLocations.BasisSourceCovers parent}
  {regular : RegularBounds.Data cap} {bounds :
    ReciprocalPaddedInverse.UniformBounds regular.padded}
  {depth floor sourceFloor : Nat} {target sourceTarget : InverseRootPolynomial.Coordinate}
  {index minimum stage : Nat} {box : Rational.Box}
  {capSample : Cap.Primitives.Sample cap differential index box}
  {polynomials : Meshes.PuncturedGrid.Exterior.CapBasisEnergy.RegularBasisPolynomials cap index box}
  {anchorBank : UniformReciprocalPrimitives.PrimitiveCells data index cover.mesh.edges}
  {bank : SourceLocations.BasisSourceLocations.SampleBank covers index}
  {basis : ReciprocalPaddedBasisBounds.BasisBounds bounds}
  {joinTarget : InverseRootPolynomial.Coordinate} {joinFloor : Nat}

open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Data.Gaussian.Basic.Canonical

variable {energyTarget : InverseRootPolynomial.Coordinate} {energyFloor energyDepth : Nat}

variable {originals :
  CommonPrimitiveSamples.BasisSourceLocations.PrimitiveBank covers index}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

namespace Traces

variable {coverFloor spatialFloor : Nat}
  {common : CommonCover.BasisCommonCover cover covers coverFloor}
  {coordinate : CommonCoordinateRequest.BasisCommonCoordinateRequest regular
    common.intervals spatialFloor}
  {arcAllowance connectorAllowance : InverseRootPolynomial.Coordinate}

/-- Construct the paid homogeneous trace on the literal joined original parent path.

The cached increment summary, corrected chart areas and signed ribbons retain exact endpoint/potential readbacks and the
combined energy, arc and connector allowance. -/
@[expose] def connection (arcRequest : CommonArcRequest.BasisCommonArcRequest
  common basis coordinate arcAllowance)
    {requests : CommonChartSchedule.BasisCommonChartRequests regular
      arcRequest.depth arcRequest.tolerance sourceTarget floor sourceFloor common.intervals}
    {plans : CommonChartSchedule.BasisCommonChartRequests.Plans capSample
      polynomials minimum requests} {readings :
      CommonChartReadings.BasisCommonChartRequests.Plans.Readings anchorBank
      bank stage requests plans}
    {paths : CommonChartPaths.BasisCommonChartRequests.Plans.Paths originals
      coefficients requests plans readings}
    (preparation : CommonEnergyPreparation.EnergyPreparation requests plans
      readings energyTarget energyFloor)
    {energies : CommonChartEnergy.Energies preparation.allowance energyFloor
      energyDepth requests plans readings}
    {samples : CommonEnergySamples.EnergySamples coefficients requests plans
      readings energies}
    (traces : CommonChartTraces.Traces arcRequest.allowance requests plans
      readings paths energies samples)
    (budget : CommonConnectorBudget.BasisCommonConnectorBudget basis requests
      connectorAllowance joinFloor)
    (nonnegative : 0 ≤ connectorAllowance)
    {connectors : CommonConnectorBank.Connectors coefficients energyDepth
      budget.tolerance requests plans readings}
    (ribbons : CommonRibbons.Connectors.RibbonSample energies samples
      connectors)
    (summary : Path.IncrementArea.Summary

        (((CommonConnectedPaths.BasisCommonChartRequests.Plans.Paths.joinedBlocks
        0 paths connectors).map (fun block => block.1 :: block.2)).flatten)) :
    Path.HomogeneousTraceConnection.HomogeneousTrace coefficients

        (((CommonConnectedPaths.BasisCommonChartRequests.Plans.Paths.joinedBlocks
        0 paths connectors).map (fun block => block.1 :: block.2)).flatten)
      (CommonTraceReadback.Readings.firstChartValue coefficients requests
        readings) (CommonTraceReadback.Readings.lastChartValue coefficients
        requests readings)
      (CommonTraceReadback.EnergySamples.firstPotential requests samples)
        (CommonTraceReadback.EnergySamples.lastPotential requests samples)
      (energyTarget + arcAllowance + connectorAllowance) := by
  let first := CommonTraceReadback.Readings.firstChartValue coefficients
    requests readings
  let trace := summary.area + Path.BoundaryRibbon.area first summary.total
  let corrected := Gaussian.Norm.Sum.Basic.gaussianSum traces.correctedAreas + ribbons.total
  have traceEq : trace = Path.IncrementArea.traceArea first

        (((CommonConnectedPaths.BasisCommonChartRequests.Plans.Paths.joinedBlocks
        0 paths connectors).map (fun block => block.1 :: block.2)).flatten) := by
    rw [Path.IncrementArea.traceArea_eq, ← summary.area_eq, ← summary.total_eq]
  have begins : first + 0 = CommonTraceReadback.Readings.firstChartValue
    coefficients requests readings := _root_.add_zero first
  have total := CommonTraceReadback.Traces.joined_total requests readings
    paths energies samples traces connectors
    (CommonParentBoundary.common_nonempty common) first 0 begins
  have identity := CommonTraceReadback.Traces.joined_trace requests readings
    paths energies samples traces connectors
    (CommonParentBoundary.common_nonempty common) first 0 begins
  rw [← traceEq, Path.IncrementArea.area_self, _root_.add_zero] at identity
  have correctedEq : corrected = -trace +
    CommonTraceReadback.EnergySamples.lastPotential requests samples -
    CommonTraceReadback.EnergySamples.firstPotential requests samples := by
    dsimp only [corrected]
    rw [ribbons.total_eq, ribbons.values_eq]
    exact identity
  exact ⟨summary, summary.total_eq.trans total, trace, traceEq, corrected, correctedEq,
    CommonRibbons.Traces.with_ribbons_lower arcRequest preparation traces
      budget nonnegative ribbons⟩

end Traces
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentTrace

end

public section

open Purelib

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartPaths.BasisCommonChartRequests

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartTraces

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonConnectedPaths.BasisCommonChartRequests.Plans

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonEndpointValues

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonEnergySamples

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentReadings.BasisCommonParentRequest

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentTrace

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonRibbons

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonTraceReadback

open Purelib.Integration.Path

open Purelib.Integration.Path.Dyadic

open Purelib.LinearAlgebra.Gaussian.Energy

/- Materialize one connected common-parent trace from the retained reading
bank, shared radial parameters and original source primitive bank. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentSample

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Approximation.InverseRootPolynomial (Gaussian Coordinate)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations (BasisSourceCovers BasisSourceLocations)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover (BasisCommonCover BasisCommonInterval)
open Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover (Cover)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives (PrimitiveCells)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedInverse (UniformBounds)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedBasisBounds (BasisBounds)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentRequest (BasisCommonParentRequest)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentReadings.BasisCommonParentRequest (Plan)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy (RegularBasisPolynomials)

variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential :
  Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : PreparedPatch parent} {data :
    UniformReciprocalModels.Data patch count}
  {cover : Cover data} {covers :
    BasisSourceCovers parent}
  {regular : RegularBounds.Data cap} {bounds :
    UniformBounds regular.padded}
  {depth floor sourceFloor : Nat} {target sourceTarget : Coordinate}
  {index minimum stage : Nat} {box : Geometry.Rational.Box}
  {capSample : Cap.Primitives.Sample cap differential index box}
  {polynomials : RegularBasisPolynomials cap
    index box}
  {anchorBank : PrimitiveCells data index
    cover.mesh.edges}
  {bank : BasisSourceLocations.SampleBank
    covers index}
  {basis : BasisBounds bounds}
  {joinTarget : Coordinate} {joinFloor : Nat}

open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisBounds (RegularBasisBounds)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisRequest (RegularBasisRequest)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartBasisRequest.AreaRequest.Evaluation (RequestedBasisEnergy)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartBasisEnergy.AreaRequest.Evaluation (BasisFanGeometry)

open _root_.Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Curves.Hyperelliptic.Readings.PreparedObservationCoercivity (coefficientNormSq)

variable {energyTarget : Coordinate} {energyFloor energyDepth : Nat}

variable {originals :
  BasisSourceLocations.PrimitiveBank
  covers index}
  {coefficients : GaussianVector genus}

open Purelib.Integration.Path.HomogeneousTraceConnection (HomogeneousTrace)

namespace BasisCommonParentRequest

variable {coverFloor : Nat} {common :
  BasisCommonCover cover covers coverFloor}
  {allowance coefficientTarget : Coordinate}

namespace Plan.Acquisition

variable {request :
  BasisCommonParentRequest common basis
  allowance coefficientTarget floor}
  {plan : Plan
    request capSample polynomials minimum}
  {acquired :
    Plan.Acquisition
    plan anchorBank bank stage}
  {energyFloor radialDepth : Nat}

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartSchedule (BasisCommonChartRequests)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartSchedule.BasisCommonChartRequests (Plans)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonEnergyPreparation (EnergyPreparation)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartEnergy (Energies)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonEnergySamples (EnergySamples)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartPaths.BasisCommonChartRequests.Plans (Paths)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonConnectorBank (Connectors)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartTraces (Traces)

/-- The complete acquired trace of one retained common parent.

The sample reuses the actual root readings, original primitive bank and common radial parameters while retaining
energies, paths, joins and endpoint values. -/
structure Sample
    (acquired : Plan.Acquisition plan anchorBank bank stage)
    (preparation : EnergyPreparation request.charts.requests plan.charts acquired.readings
      allowance energyFloor)
    (originals : BasisSourceLocations.PrimitiveBank covers index)
    (coefficients : GaussianVector genus) (radialDepth : Nat) where
  /-- The actual chart energies at the retained common radial depth. -/ energies : Energies
    preparation.allowance energyFloor radialDepth request.charts.requests plan.charts acquired.readings
  /-- The coefficient-weighted energy samples on the acquired chart readings. -/ samples :
    EnergySamples coefficients request.charts.requests plan.charts acquired.readings energies
  /-- The actual paths acquired from the original basis primitive bank. -/ paths : Paths originals coefficients
    request.charts.requests plan.charts acquired.readings
  /-- The retained physical connectors between the original common intervals. -/ connectors :
    Connectors coefficients radialDepth request.connectors.tolerance request.charts.requests
    plan.charts acquired.readings
  /-- The certified chart traces on the actual paths and energy samples. -/ traces : Traces
    request.arcs.allowance request.charts.requests plan.charts acquired.readings paths energies samples
  /-- The retained ribbon samples joining the actual chart energy samples. -/ ribbons : Connectors.RibbonSample energies
    samples connectors
  /-- The cached first and last source/chart endpoint combinations. -/ endpoints : Paths.Extremes paths
  /-- The homogeneous connection for the complete joined parent path with its actual endpoint potentials. -/ connection
    : HomogeneousTrace coefficients
    (((Paths.joinedBlocks 0 paths connectors).map (fun block => block.1 :: block.2)).flatten)
    (Readings.firstChartValue coefficients request.charts.requests acquired.readings)
    (Readings.lastChartValue coefficients request.charts.requests acquired.readings)
    (EnergySamples.firstPotential request.charts.requests samples) (EnergySamples.lastPotential request.charts.requests
      samples)
    (allowance + allowance + allowance)

constructive_injectivity Sample

/-- Acquire the complete connected common-parent trace at a paid radial depth.

The builder shares the original root readings and primitive bank across energies, paths, connectors, ribbons and cached
endpoint readbacks. -/
@[expose] def sample (acquired : Plan.Acquisition plan anchorBank bank stage)
    (preparation : EnergyPreparation request.charts.requests plan.charts acquired.readings
      allowance energyFloor)
    (originals : BasisSourceLocations.PrimitiveBank covers index)
    (coefficients : GaussianVector genus)
    (parameters : RadialTriangles.Parameters radialDepth)
    (branch : HyperellipticReciprocal.originOrder curve = 1)
    (later : preparation.radialDepth ≤ radialDepth) :
      Sample
      acquired preparation originals coefficients radialDepth := by
  let energies := preparation.acquire parameters acquired.orientation later
  let samples := EnergySamples.build coefficients request.charts.requests plan.charts acquired.readings energies
  let paths := Plans.acquirePaths originals coefficients request.charts.requests plan.charts acquired.readings
  let connectors := CommonConnectorBank.connect coefficients radialDepth branch request.charts.requests plan.charts
    acquired.readings
    (acquired.geometry.inside request.charts.requests plan.charts acquired.readings) request.connectors.junctions
      acquired.joins_later
  let traces := Traces.ofRequest request.arcs branch request.charts.requests plan.charts acquired.readings paths
    energies samples
  let ribbons := Connectors.sampleRibbons energies samples connectors request.connectors.positive.le
  let endpoints := Paths.extremes paths
  let connection := Traces.connection request.arcs preparation traces request.connectors request.positive.le ribbons
    (Paths.joinedSummary 0 paths connectors)
  exact ⟨energies, samples, paths, connectors, traces, ribbons, endpoints, connection⟩

end Plan.Acquisition
end BasisCommonParentRequest
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentSample

end
