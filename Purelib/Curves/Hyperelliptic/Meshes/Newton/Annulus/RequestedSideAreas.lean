module
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchCellWinding
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.Faces
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.LiftedBoundary
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.PrimitiveComparison
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.SideOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.HoleSourceChords
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.FacePerimeters
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RequestedHoleCentering
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.WeightedPerimeterAreas
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PerimeterEndpointRequest
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonAreaRate
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.FineSideAreas
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BandOccurrenceRequests
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NormalizedNumerics
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Roots.Newton.NewtonBandBounds
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandFamilies
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples
import Purelib.Roots.Newton.Band.Basic
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Roots.State.Raw
import Purelib.Roots.State.WindingOne.Basic
import Purelib.Roots.State.WindingOne.Raw
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts

public section

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic

/-! Requested shrinking bounds on the actual annular outer-side readings.
The shared band, source occurrence order, face sheets and fine traces all
come from the retained excision and numerical banks. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.RequestedSideAreas

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {original : Branches.BranchCellBank curve branches higher}
  {preparation : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonPreparation original} {target radius :
    Fraction.Rational}
  {grid : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonGrid preparation target radius} {index :
    Branches.BranchIsolation.Data.Index branches}
  {annulus : Faces.AnnularFaces grid index} {lifted : Meshes.LiftedPuncturedGrid
    grid.punctured} {region : LiftedBoundary.Lifted annulus lifted}
  {domains : PuncturedGrid.Face.DomainBanks.FaceDomainBank lifted.frames grid.faces.regulars}
  {cuts : PuncturedGrid.RegularDomainMeshes.RegularMeshes.CommonCuts domains} {coarseDepth : Nat}
    {fixed : (sheet : Fin 2) → PuncturedGrid.RegularDomainMeshes.RegularMeshes.Preflights domains
    sheet}
  {meshTarget : Fraction.Rational} {i j : Fin genus} {stage : Nat} {cache :
    PuncturedGrid.RegularDomainMeshes.RegularMeshes.Numerics domains stage}
  {request : PuncturedGrid.TwoSheetBilinearRequest.TwoSheetRequest (fun sheet =>
    PuncturedGrid.RegularDomainMeshes.RegularMeshes.build domains cuts sheet coarseDepth) fixed
    meshTarget}

/-- Prepare the original annular outer-side requests on the supplied trace bank before selecting a shared numerical
stage. -/
@[expose] def sideRequests (prepared : PrimitiveComparison.Lifted.OuterPreparation
  region) (traces : PuncturedGrid.BandOccurrenceRequests.PerimeterTraceBank request) (i j : Fin
  genus) :=
  PuncturedGrid.BandOccurrenceRequests.BandOccurrenceBank.build traces (grid.bands.entries.get
    index) i j (SideOccurrences.sideOccurrences prepared)

/-- Bound the centered original annular outer area by its squared occurrence count and retained Newton radius estimate.

The retained annular path certifies every fine-side boundary premise; the exact band requests and common late cache
determine the area readings. -/
theorem centeredSideArea_bound (prepared :
  PrimitiveComparison.Lifted.OuterPreparation region)
    (samples : PuncturedGrid.RequestedHoleCentering.CenteredPerimeters request cache i j) (lengths
      : PuncturedGrid.WeightedPerimeterAreas.CenteredPerimeters.Lengths samples)
    (references : PuncturedGrid.BandOccurrenceRequests.BandOccurrenceBank samples.traces
      (grid.bands.entries.get index) i j (SideOccurrences.sideOccurrences prepared))
    (later : references.index ≤ stage) :
    Gaussian.Norm.Basic.normSq (FineSideAreas.centeredSideArea prepared
      samples) ≤
      (region.outer.length : Fraction.Rational) * ((region.outer.length : Fraction.Rational) *
        (RootContinuation.PreparedNewtonAreaRate.PreparedBandFamily.areaCoefficient (curve := curve) (current :=
          (Branches.BranchCellWinding.state original index).raw) (preparation.profiles.get
          index).differentials *
          (grid.bands.entries.get index).selection.sample.output.radius^2)) := by
  have estimate := PuncturedGrid.BandOccurrenceRequests.BandOccurrenceBank.sum_bound samples
    lengths references (SideOccurrences.sideOccurrences_onBoundary prepared) later
  rw [(SideOccurrences.sideOccurrences_count prepared)] at estimate
  exact estimate

/-- Bound the fine annular outer area after subtracting its original source chords.

The estimate retains both the endpoint allowance and shrinking Newton contribution at their common late sample stage,
including the complete fine-path and primitive-origin contributions. -/
theorem fineSideArea_bound (prepared : PrimitiveComparison.Lifted.OuterPreparation
  region)
    (samples : PuncturedGrid.RequestedHoleCentering.CenteredPerimeters request cache i j) (lengths
      : PuncturedGrid.WeightedPerimeterAreas.CenteredPerimeters.Lengths samples)
    (perimeters : PuncturedGrid.Matched.FacePerimeters (request := request)
      cache.normalize i j)
    (left : PuncturedGrid.TrianglePrimitiveReadings.TriangleReadings (cache.get i) lifted.mesh)
      (right : PuncturedGrid.TrianglePrimitiveReadings.TriangleReadings (cache.get j) lifted.mesh)
    (references : PuncturedGrid.BandOccurrenceRequests.BandOccurrenceBank samples.traces
      (grid.bands.entries.get index) i j (SideOccurrences.sideOccurrences prepared))
    {error : Fraction.Rational} (endpoints :
      PuncturedGrid.PerimeterEndpointRequest fixed i j error)
    (later : references.index ≤ stage) (endpointsLater : endpoints.index ≤ stage) :
    Gaussian.Norm.Basic.normSq (FineSideAreas.fineSideArea prepared
      perimeters - Gaussian.Norm.Sum.Basic.gaussianSum (prepared.sources.map
      (PuncturedGrid.HoleSourceChords.BranchCellBank.TriangleReadings.sourceChord left right))) ≤
      2 * ((region.outer.length : Fraction.Rational) * ((region.outer.length : Fraction.Rational) * error) +
        (region.outer.length : Fraction.Rational) * ((region.outer.length : Fraction.Rational) *
          (RootContinuation.PreparedNewtonAreaRate.PreparedBandFamily.areaCoefficient (curve := curve) (current :=
            (Branches.BranchCellWinding.state original index).raw) (preparation.profiles.get
            index).differentials *
            (grid.bands.entries.get index).selection.sample.output.radius^2))) := by
  have discrepancy := FineSideAreas.fineSideArea_readback prepared samples
    perimeters left right endpoints endpointsLater
  have centered := RequestedSideAreas.centeredSideArea_bound prepared samples
    lengths references later
  have estimate := (Gaussian.Norm.Bounds.normSq_add_le_two
    (FineSideAreas.fineSideArea prepared perimeters -
      Gaussian.Norm.Sum.Basic.gaussianSum (prepared.sources.map
      (PuncturedGrid.HoleSourceChords.BranchCellBank.TriangleReadings.sourceChord left right)) -
      FineSideAreas.centeredSideArea prepared samples)
    (FineSideAreas.centeredSideArea prepared samples)).trans
      (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Fraction.Order.Arithmetic.add_le_add_direct discrepancy centered) (by decide))
  rw [sub_add_cancel] at estimate
  exact estimate

end Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.RequestedSideAreas
