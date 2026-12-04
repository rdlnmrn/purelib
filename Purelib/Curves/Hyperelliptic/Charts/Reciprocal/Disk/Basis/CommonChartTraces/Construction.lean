module
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartEnergy
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartReadings
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartSchedule
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCoordinateRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonEnergySamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CoordinatePolynomial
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
import Purelib.Integration.Path.HomogeneousTraceConnection
import Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Riemann.Integration.PreparedSubdivisionModelCore
import Purelib.Riemann.Normalization.InverseRootPolynomial
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartPaths
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonEnergyPreparation
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonArcRequest
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartArcs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcOwners
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartAcquisition
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartBudget
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartPath
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PathValues
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartBasisArcs
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartBasisRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartReadings
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.VertexPaths
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.VertexRequests
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedRootGeometry
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalRootChannels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisRequest
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Integration.Path.IncrementArea
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Riemann.Integration.PreparedConstantModels
import Purelib.Riemann.Normalization.InverseModelRootChannels
import Purelib.Riemann.Normalization.InverseModelRootSamples
import Purelib.Riemann.RootContinuation.CertifiedSquareRoot
import Purelib.Riemann.RootContinuation.RootRadialGeometry
import Purelib.Riemann.RootContinuation.SquareRootChannelOwnership
import Purelib.Riemann.Topology.SquareRootContinuationChain

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Rat.Fraction.Order

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartPaths.BasisCommonChartRequests

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartReadings.BasisCommonChartRequests

open Purelib.Approximation

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib.Integration

open Purelib

open Purelib.Riemann

public section

/-! Construct the homogeneous trace certificates for the original common chart polygons and
read their corrected areas in interval order. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartTraces

open Purelib.Riemann.RootContinuation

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
  {depth floor sourceFloor : Nat} {target sourceTarget : Normalization.InverseRootPolynomial.Coordinate}
  {index minimum stage : Nat} {box : Rational.Box}
  {capSample : Cap.Primitives.Sample cap differential index box}
  {polynomials : Meshes.PuncturedGrid.Exterior.CapBasisEnergy.RegularBasisPolynomials cap index box}
  {anchorBank : UniformReciprocalPrimitives.PrimitiveCells data index cover.mesh.edges}
  {bank : SourceLocations.BasisSourceLocations.SampleBank covers index}
  {basis : ReciprocalPaddedBasisBounds.BasisBounds bounds}
  {joinTarget : Normalization.InverseRootPolynomial.Coordinate} {joinFloor : Nat}

open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Data.Gaussian.Basic.Canonical

variable {energyTarget : Normalization.InverseRootPolynomial.Coordinate} {energyFloor energyDepth : Nat}

variable {originals :
  CommonPrimitiveSamples.BasisSourceLocations.PrimitiveBank covers index}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

/-- The dependent homogeneous trace certificates for the original common-chart polygons.

Each certificate keeps its actual polynomial endpoints, cached fan potentials and separately paid fan and arc errors. -/
@[expose] def Traces (arcAllowance : Normalization.InverseRootPolynomial.Coordinate) :
    {intervals : List (CommonCover.BasisCommonInterval cover covers)} →
    (requests : CommonChartSchedule.BasisCommonChartRequests regular depth
      target sourceTarget floor sourceFloor intervals) →
    (plans : CommonChartSchedule.BasisCommonChartRequests.Plans capSample
      polynomials minimum requests) → (readings :
      Plans.Readings anchorBank
      bank stage requests plans) →
    (paths : Plans.Paths originals
      coefficients requests plans readings) →
    (energies : CommonChartEnergy.Energies energyTarget energyFloor
      energyDepth requests plans readings) →
    CommonEnergySamples.EnergySamples coefficients requests plans readings
      energies → Type
  | _, .nil => fun _ _ _ _ _ => PUnit
  | _, .cons _ tail => fun plans readings paths energies samples =>
      Path.HomogeneousTraceConnection.HomogeneousTrace coefficients (paths.1.paired.pairs.map Prod.snd)
        (polynomials.value coefficients readings.1.evaluated.first.root.coordinate)
        (polynomials.value coefficients readings.1.evaluated.last.root.coordinate)
        samples.1.firstPotential samples.1.lastPotential (energies.1.val.error + arcAllowance) ×
      CommonChartTraces.Traces arcAllowance tail plans.2
        readings.2 paths.2 energies.2 samples.2

namespace Traces

/-- Build every original chart trace from its cached fan sample and paid coordinate arc bounds. -/
@[expose] def build (basis : ReciprocalPaddedBasisBounds.BasisBounds bounds)
    (branch : HyperellipticReciprocal.originOrder curve = 1)
    (padded : target ≤ regular.padded.squareTolerance) (mesh : target ≤ quarterRadius 1 depth)
    (arcAllowance : Normalization.InverseRootPolynomial.Coordinate) (nonnegative : 0 ≤ arcAllowance) :
    {intervals : List (CommonCover.BasisCommonInterval cover covers)} →
    (requests : CommonChartSchedule.BasisCommonChartRequests regular depth
      target sourceTarget floor sourceFloor intervals) →
    (plans : CommonChartSchedule.BasisCommonChartRequests.Plans capSample
      polynomials minimum requests) → (readings :
      Plans.Readings anchorBank
      bank stage requests plans) →
    (paths : Plans.Paths originals
      coefficients requests plans readings) →
    (energies : CommonChartEnergy.Energies energyTarget energyFloor
      energyDepth requests plans readings) →
    (samples : CommonEnergySamples.EnergySamples coefficients requests plans
      readings energies) →
    (coordinates : CommonCoordinateRequest.BasisCommonCoordinateBounds
      regular intervals) →
    CommonArcRequest.BasisCommonCoordinateBounds.ArcPaid basis depth
      arcAllowance coordinates → Traces arcAllowance
      requests plans readings paths energies samples
  | _, .nil => fun _ _ _ _ _ coordinates _ =>
      match coordinates with
      | .nil => ⟨⟩
  | _, .cons _ tail => fun plans readings paths energies samples coordinates paid =>
      match coordinates, paid with
      | .cons head remaining, paid =>
        let reading := readings.1
        let headTrace := IntervalChartArcs.BasisIntervalChartRequest.Plan.Evaluation.PathData.trace
          reading.evaluated paths.1 energies.1.val samples.1 basis head
          (CoordinatePolynomial.build reading.sample)
          branch padded mesh arcAllowance nonnegative paid.1
        ⟨headTrace, Traces.build basis branch padded
          mesh arcAllowance nonnegative tail plans.2 readings.2 paths.2 energies.2 samples.2 remaining paid.2⟩

variable {arcAllowance : Normalization.InverseRootPolynomial.Coordinate}

/-- Read the cached corrected chart areas in original interval order. -/
@[expose] def correctedAreas : {intervals : List
  (CommonCover.BasisCommonInterval cover covers)} →
    {requests : CommonChartSchedule.BasisCommonChartRequests regular depth
      target sourceTarget floor sourceFloor intervals} →
    {plans : CommonChartSchedule.BasisCommonChartRequests.Plans capSample
      polynomials minimum requests} → {readings :
      Plans.Readings anchorBank
      bank stage requests plans} →
    {paths : Plans.Paths originals
      coefficients requests plans readings} →
    {energies : CommonChartEnergy.Energies energyTarget energyFloor
      energyDepth requests plans readings} →
    {samples : CommonEnergySamples.EnergySamples coefficients requests plans
      readings energies} →
    Traces arcAllowance requests plans readings paths
      energies samples → List Normalization.InverseRootPolynomial.Gaussian
  | _, .nil => fun _ => []
  | _, .cons _ tail => fun traces =>
      let headTrace := traces.1
      let tailTraces := traces.2
      headTrace.corrected :: Traces.correctedAreas (requests := tail) tailTraces

variable {coverFloor spatialFloor : Nat}
  {common : CommonCover.BasisCommonCover cover covers coverFloor}
  {coordinate : CommonCoordinateRequest.BasisCommonCoordinateRequest regular
    common.intervals spatialFloor}
  {parentAllowance : Normalization.InverseRootPolynomial.Coordinate}

/-- Construct the original chart traces from the retained arc request, acquired fan energies and cached samples. -/
@[expose] def ofRequest (arcRequest : CommonArcRequest.BasisCommonArcRequest
  common basis coordinate parentAllowance)
    (branch : HyperellipticReciprocal.originOrder curve = 1)
    (requests : CommonChartSchedule.BasisCommonChartRequests regular
      arcRequest.depth arcRequest.tolerance sourceTarget floor sourceFloor common.intervals)
    (plans : CommonChartSchedule.BasisCommonChartRequests.Plans capSample
      polynomials minimum requests) (readings :
      Plans.Readings anchorBank
      bank stage requests plans)
    (paths : Plans.Paths originals
      coefficients requests plans readings)
    (energies : CommonChartEnergy.Energies energyTarget energyFloor
      energyDepth requests plans readings)
    (samples : CommonEnergySamples.EnergySamples coefficients requests plans
      readings energies) :
    Traces arcRequest.allowance requests plans readings
      paths energies samples :=
  build basis branch
    (arcRequest.coordinate_tolerance.trans coordinate.padded) arcRequest.mesh
    arcRequest.allowance arcRequest.positive.le requests plans readings paths energies samples coordinate.bounds
      arcRequest.arc_paid

end Traces
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartTraces
