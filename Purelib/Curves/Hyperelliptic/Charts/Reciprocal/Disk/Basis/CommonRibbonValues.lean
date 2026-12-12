module

public import Purelib.Curves.Hyperelliptic.Basic
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartEnergy
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartReadings
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartSchedule
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonConnectorBank
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonEnergySamples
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
public import Purelib.Geometry.Path.Gaussian.BoundaryRibbon
public import Purelib.LinearAlgebra.Gaussian.Energy
public import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
public import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
public import Purelib.Approximation.InverseRootPolynomial

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

/-!
# Signed physical ribbon values from cached common-chart endpoint potentials

Separates the `ribbonValues` computation from the heavier lower-bound and
coercivity proofs in `CommonRibbons` so `CommonTraceReadback` compiles in
parallel with `CommonRibbons`.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonRibbons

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
  {joinTarget : InverseRootPolynomial.Coordinate}
  {energyTarget : InverseRootPolynomial.Coordinate} {energyFloor energyDepth : Nat}

namespace Connectors

variable {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

/-- The signed physical ribbons between consecutive original chart fan samples.

Each ribbon retains both cached endpoint potentials and subtracts the actual connector endpoint area. -/
@[expose] def ribbonValues : {intervals : List
  (CommonCover.BasisCommonInterval cover covers)} →
    (requests : CommonChartSchedule.BasisCommonChartRequests regular depth
      target sourceTarget floor sourceFloor intervals) →
    {plans : CommonChartSchedule.BasisCommonChartRequests.Plans capSample
      polynomials minimum requests} → {readings :
      CommonChartReadings.BasisCommonChartRequests.Plans.Readings anchorBank
      bank stage requests plans} →
    (energies : CommonChartEnergy.Energies energyTarget energyFloor
      energyDepth requests plans readings) →
    CommonEnergySamples.EnergySamples coefficients requests plans readings
      energies →
    CommonConnectorBank.Connectors coefficients energyDepth joinTarget
      requests plans readings → List InverseRootPolynomial.Gaussian
  | _, .nil, _, _, _, _, _ => []
  | _, .cons _ .nil, _, _, _, _, _ => []
  | _, .cons _ (.cons next remaining), _, _, energies, samples, connectors =>
      (samples.2.1.firstPotential - samples.1.lastPotential -
        Path.BoundaryRibbon.area connectors.1.firstValue connectors.1.lastValue) ::
      Connectors.ribbonValues (.cons next
        remaining) energies.2 samples.2 connectors.2

end Connectors

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonRibbons
