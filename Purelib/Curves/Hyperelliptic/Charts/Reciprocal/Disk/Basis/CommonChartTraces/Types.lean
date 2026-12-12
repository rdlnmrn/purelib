module

public import Purelib.Curves.Hyperelliptic.Basic
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartEnergy
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartPaths
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartReadings
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartSchedule
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonEnergySamples
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives
public import Purelib.Curves.Hyperelliptic.Differentials.Basic
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
public import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Integration.Path.HomogeneousTraceConnection
public import Purelib.LinearAlgebra.Gaussian.Energy
public import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
public import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
public import Purelib.Approximation.InverseRootPolynomial

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

/-!
# Common-chart homogeneous trace family and corrected-area readback

Separates the `Traces` type family and its `correctedAreas` readback from the
heavier construction proofs so downstream trace/ribbon layers compile in parallel
with `CommonChartTraces.Construction`.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartTraces

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartPaths.BasisCommonChartRequests
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartReadings.BasisCommonChartRequests
open Purelib.Curves
open Purelib.Geometry
open Purelib.Integration
open Purelib.Curves.Hyperelliptic

variable {genus count : Nat} {curve : Basic.HyperellipticCurve genus}
  {differential : Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap : ReciprocalInnerInverse.Data curve collar}
  {parent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch parent}
  {data : UniformReciprocalModels.Data patch count}
  {cover : UniformReciprocalCover.Cover data} {covers : SourceLocations.BasisSourceCovers parent}
  {regular : RegularBounds.Data cap}
  {depth floor sourceFloor : Nat} {target sourceTarget : InverseRootPolynomial.Coordinate}
  {index minimum stage : Nat} {box : Rational.Box}
  {capSample : Cap.Primitives.Sample cap differential index box}
  {polynomials : Meshes.PuncturedGrid.Exterior.CapBasisEnergy.RegularBasisPolynomials cap index box}
  {anchorBank : UniformReciprocalPrimitives.PrimitiveCells data index cover.mesh.edges}
  {bank : SourceLocations.BasisSourceLocations.SampleBank covers index}
  {energyTarget : InverseRootPolynomial.Coordinate} {energyFloor energyDepth : Nat}
  {originals : CommonPrimitiveSamples.BasisSourceLocations.PrimitiveBank covers index}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

/-- The dependent homogeneous trace certificates for the original common-chart polygons.

Each certificate keeps its actual polynomial endpoints, cached fan potentials and separately paid fan and arc errors. -/
@[expose] def Traces (arcAllowance : InverseRootPolynomial.Coordinate) :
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

variable {arcAllowance : InverseRootPolynomial.Coordinate}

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
      energies samples → List InverseRootPolynomial.Gaussian
  | _, .nil => fun _ => []
  | _, .cons _ tail => fun traces =>
      let headTrace := traces.1
      let tailTraces := traces.2
      headTrace.corrected :: Traces.correctedAreas (requests := tail) tailTraces

end Traces

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartTraces
