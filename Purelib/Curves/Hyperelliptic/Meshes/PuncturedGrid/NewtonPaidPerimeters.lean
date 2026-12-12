module
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Roots.State.Raw

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PerimeterGeometry
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.SidePreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RequestedHoleCentering
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SideCenteredRemainder
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Roots.Newton.NewtonBandBounds
public import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonAreaRate
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandFamilies
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NewtonBandPerimeterArea
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.WeightedPerimeterAreas
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.FacePerimeters
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NormalizedNumerics
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Integration.Path.JoinedTrace
import Purelib.Integration.Path.NoisyPathArea
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Curves.Hyperelliptic.Integration.RectangularCenteredPerimeter
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedSideTrace
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedVerticalSideTrace
import Purelib.Curves.Hyperelliptic.Paths.RectangularPerimeterTraces
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Roots.Newton.Band.Basic

open Purelib.Roots.Newton

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.SidePreparation

open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonAreaRate

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib.Curves.Hyperelliptic

open Purelib.Roots

@[expose] public section

/-! Paid full-area bounds on normalized sides of the shared Newton band.
The area radius is chosen before extraction, and junction tolerances after
the trace is fixed. The inner grid hole is not identified with this band. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NewtonPaidPerimeters

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {cuts : RegularDomainMeshes.RegularMeshes.CommonCuts domains} {coarseDepth : Nat}
    {fixed : (sheet : Fin 2) → RegularDomainMeshes.RegularMeshes.Preflights domains
    sheet}
  {target : Fraction.Rational} {i j : Fin genus} {stage : Nat} {cache :
    RegularDomainMeshes.RegularMeshes.Numerics domains stage}
  {request : TwoSheetBilinearRequest.TwoSheetRequest (fun sheet =>
    RegularDomainMeshes.RegularMeshes.build domains cuts sheet coarseDepth) fixed
    target}

namespace CenteredPerimeters
variable {bandAmbient : Rational.Box} {current : State.Raw.RawWindingState curve.polynomial bandAmbient}
  {profile : NewtonBandBounds.Profile curve.squarefree current.box}
  {family : RootContinuation.PreparedNewtonBandFamilies.DifferentialFamily profile genus}
  {areaTarget radius periodTarget : Fraction.Rational}

/-- The normalized original bottom perimeter area meets the paid Newton radius target.

The retained reference request must be sufficiently late, and all actual trace vertices must lie on a common side of the
extracted band. -/
theorem bottom_newton_area_paid (samples : RequestedHoleCentering.CenteredPerimeters
  request cache i j)
    (lengths : WeightedPerimeterAreas.CenteredPerimeters.Lengths samples) (position :
      Fin base.faces.regulars.length) (sheet : Fin 2)
    (radiusBudget : RootContinuation.PreparedNewtonBandSamples.PreparedBandBudget
      (PreparedBandFamily.areaCoefficient family) areaTarget radius)
    (band : RootContinuation.PreparedNewtonBandFamilies.PreparedBandFamily family periodTarget radiusBudget.size)
    (references : SideGeometry.Request
      (SideGeometry.bottom ((domains.get position).domain sheet)
        ((samples.traces.get position).get sheet))
      ((domains.get position).domain sheet) (Periods.PeriodMatrix.standardDifferential i)
        (Periods.PeriodMatrix.standardDifferential j)
      (PreparedBandFamily.sideBudget band (((samples.traces.get position).get
        sheet).bottom.vertices.rest.length)).tolerance)
    (inside : ∀ vertex, band.selection.sample.output.box.Contains
      (((samples.traces.get position).get sheet).bottom.point vertex))
    (side : ∀ first last, Paths.PreparedBoundarySegments.SameSide band.selection.sample.output.box
      (((samples.traces.get position).get sheet).bottom.point first)
      (((samples.traces.get position).get sheet).bottom.point last))
    (later : references.index ≤ stage) :
    Gaussian.Norm.Basic.normSq (SideCenteredRemainder.sideCenteredArea
      ((samples.samples.get position).get sheet) .bottom) ≤ areaTarget := by
  have bound := NewtonBandPerimeterArea.SideGeometry.bottom_band_area_bound
    ((domains.get position).domain sheet)
    ((samples.traces.get position).get sheet) ((lengths.get position).get sheet) band
    ((PreparedBandFamily.sideBudget band _))
      ((PreparedBandFamily.sideBudget_padding_le band _)) references inside side
      later
    (cache.normalize.atDomain position sheet i) (cache.normalize.atDomain position sheet j)
    ((samples.samples.get position).get sheet)
  exact bound.trans (PreparedBandFamily.quadratic_paid radiusBudget band)

/-- The normalized original top perimeter area meets the paid Newton radius target.

The retained reference request must be sufficiently late, and all actual trace vertices must lie on a common side of the
extracted band. -/
theorem top_newton_area_paid (samples : RequestedHoleCentering.CenteredPerimeters
  request cache i j)
    (lengths : WeightedPerimeterAreas.CenteredPerimeters.Lengths samples) (position :
      Fin base.faces.regulars.length) (sheet : Fin 2)
    (radiusBudget : RootContinuation.PreparedNewtonBandSamples.PreparedBandBudget
      (PreparedBandFamily.areaCoefficient family) areaTarget radius)
    (band : RootContinuation.PreparedNewtonBandFamilies.PreparedBandFamily family periodTarget radiusBudget.size)
    (references : SideGeometry.Request
      (SideGeometry.top ((domains.get position).domain sheet)
        ((samples.traces.get position).get sheet))
      ((domains.get position).domain sheet) (Periods.PeriodMatrix.standardDifferential i)
        (Periods.PeriodMatrix.standardDifferential j)
      (PreparedBandFamily.sideBudget band (((samples.traces.get position).get
        sheet).top.vertices.rest.length)).tolerance)
    (inside : ∀ vertex, band.selection.sample.output.box.Contains
      (((samples.traces.get position).get sheet).top.point vertex))
    (side : ∀ first last, Paths.PreparedBoundarySegments.SameSide band.selection.sample.output.box
      (((samples.traces.get position).get sheet).top.point first)
      (((samples.traces.get position).get sheet).top.point last))
    (later : references.index ≤ stage) :
    Gaussian.Norm.Basic.normSq (SideCenteredRemainder.sideCenteredArea
      ((samples.samples.get position).get sheet) .top) ≤ areaTarget := by
  have bound := NewtonBandPerimeterArea.SideGeometry.top_band_area_bound
    ((domains.get position).domain sheet)
    ((samples.traces.get position).get sheet) ((lengths.get position).get sheet) band
    ((PreparedBandFamily.sideBudget band _))
      ((PreparedBandFamily.sideBudget_padding_le band _)) references inside side
      later
    (cache.normalize.atDomain position sheet i) (cache.normalize.atDomain position sheet j)
    ((samples.samples.get position).get sheet)
  exact bound.trans (PreparedBandFamily.quadratic_paid radiusBudget band)

/-- The normalized original left perimeter area meets the paid Newton radius target.

The retained reference request must be sufficiently late, and all actual trace vertices must lie on a common side of the
extracted band. -/
theorem left_newton_area_paid (samples : RequestedHoleCentering.CenteredPerimeters
  request cache i j)
    (lengths : WeightedPerimeterAreas.CenteredPerimeters.Lengths samples) (position :
      Fin base.faces.regulars.length) (sheet : Fin 2)
    (radiusBudget : RootContinuation.PreparedNewtonBandSamples.PreparedBandBudget
      (PreparedBandFamily.areaCoefficient family) areaTarget radius)
    (band : RootContinuation.PreparedNewtonBandFamilies.PreparedBandFamily family periodTarget radiusBudget.size)
    (references : SideGeometry.Request
      (SideGeometry.left ((domains.get position).domain sheet)
        ((samples.traces.get position).get sheet))
      ((domains.get position).domain sheet) (Periods.PeriodMatrix.standardDifferential i)
        (Periods.PeriodMatrix.standardDifferential j)
      (PreparedBandFamily.sideBudget band (((samples.traces.get position).get
        sheet).left.vertices.rest.length)).tolerance)
    (inside : ∀ vertex, band.selection.sample.output.box.Contains
      (((samples.traces.get position).get sheet).left.point vertex))
    (side : ∀ first last, Paths.PreparedBoundarySegments.SameSide band.selection.sample.output.box
      (((samples.traces.get position).get sheet).left.point first)
      (((samples.traces.get position).get sheet).left.point last))
    (later : references.index ≤ stage) :
    Gaussian.Norm.Basic.normSq (SideCenteredRemainder.sideCenteredArea
      ((samples.samples.get position).get sheet) .left) ≤ areaTarget := by
  have bound := NewtonBandPerimeterArea.SideGeometry.left_band_area_bound
    ((domains.get position).domain sheet)
    ((samples.traces.get position).get sheet) ((lengths.get position).get sheet) band
    ((PreparedBandFamily.sideBudget band _))
      ((PreparedBandFamily.sideBudget_padding_le band _)) references inside side
      later
    (cache.normalize.atDomain position sheet i) (cache.normalize.atDomain position sheet j)
    ((samples.samples.get position).get sheet)
  exact bound.trans (PreparedBandFamily.quadratic_paid radiusBudget band)

/-- The normalized original right perimeter area meets the paid Newton radius target.

The retained reference request must be sufficiently late, and all actual trace vertices must lie on a common side of the
extracted band. -/
theorem right_newton_area_paid (samples : RequestedHoleCentering.CenteredPerimeters
  request cache i j)
    (lengths : WeightedPerimeterAreas.CenteredPerimeters.Lengths samples) (position :
      Fin base.faces.regulars.length) (sheet : Fin 2)
    (radiusBudget : RootContinuation.PreparedNewtonBandSamples.PreparedBandBudget
      (PreparedBandFamily.areaCoefficient family) areaTarget radius)
    (band : RootContinuation.PreparedNewtonBandFamilies.PreparedBandFamily family periodTarget radiusBudget.size)
    (references : SideGeometry.Request
      (SideGeometry.right ((domains.get position).domain sheet)
        ((samples.traces.get position).get sheet))
      ((domains.get position).domain sheet) (Periods.PeriodMatrix.standardDifferential i)
        (Periods.PeriodMatrix.standardDifferential j)
      (PreparedBandFamily.sideBudget band (((samples.traces.get position).get
        sheet).right.vertices.rest.length)).tolerance)
    (inside : ∀ vertex, band.selection.sample.output.box.Contains
      (((samples.traces.get position).get sheet).right.point vertex))
    (side : ∀ first last, Paths.PreparedBoundarySegments.SameSide band.selection.sample.output.box
      (((samples.traces.get position).get sheet).right.point first)
      (((samples.traces.get position).get sheet).right.point last))
    (later : references.index ≤ stage) :
    Gaussian.Norm.Basic.normSq (SideCenteredRemainder.sideCenteredArea
      ((samples.samples.get position).get sheet) .right) ≤ areaTarget := by
  have bound := NewtonBandPerimeterArea.SideGeometry.right_band_area_bound
    ((domains.get position).domain sheet)
    ((samples.traces.get position).get sheet) ((lengths.get position).get sheet) band
    ((PreparedBandFamily.sideBudget band _))
      ((PreparedBandFamily.sideBudget_padding_le band _)) references inside side
      later
    (cache.normalize.atDomain position sheet i) (cache.normalize.atDomain position sheet j)
    ((samples.samples.get position).get sheet)
  exact bound.trans (PreparedBandFamily.quadratic_paid radiusBudget band)

end CenteredPerimeters
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NewtonPaidPerimeters
