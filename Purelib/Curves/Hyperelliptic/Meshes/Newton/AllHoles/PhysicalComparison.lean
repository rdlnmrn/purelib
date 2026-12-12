module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Data.List.Map

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.Excision
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.PairedAnnuli
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.PairedComparison
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.PhysicalSides
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.PrimitiveComparison
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.HoleSides
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.PhysicalRemainder
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CrossingTriangleAreas
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.GlobalPerimeterIdentity
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.HoleAreaRemainder
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.FacePerimeters
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PhysicalComponentCorrection
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularSideNeighbors
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SewnBilinearRequest
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.Bilinear.Samples
import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.PhysicalReadback
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.AreaRequests
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.CutBalance
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.PairedAreaRequests
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.PairedCutRequests
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.PrimitiveComparison
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.Forest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.MagnitudeBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NormalizedNumerics
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PhysicalComponentValues
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Integration.Path.PairedOccurrenceArea
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Branches.NewtonCutPrimitiveArea
import Purelib.Curves.Hyperelliptic.Branches.NewtonCutPrimitiveSources
import Purelib.Curves.Hyperelliptic.Branches.NewtonPairedCutRequests
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Roots.Newton.NewtonPathBudget
import Purelib.Curves.Hyperelliptic.Topology.NewtonPairedSewnAreaRequests
import Purelib.Curves.Hyperelliptic.Topology.NewtonSewnExcision
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Surface.Boundary.ProjectedAreaCancellation
import Purelib.Topology.Surface.Cut.Patch
import Purelib.Topology.Surface.Cut.PrimitiveJumps
import Purelib.Topology.Surface.Sewing.Bilinear.Requests
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Topology.Surface.Sewing.SewingConnected
import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Topology.Surface.Sewing.SewnPrimitivePaths
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

public section

/-! Aggregate the proved annular source-chord cancellations on the full physical boundary. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.PhysicalComparison

open Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.PhysicalReadback.NewtonPreparation.FamilyAreaRequest
open Purelib.Curves
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Curves.Hyperelliptic
open Purelib

open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {original : Branches.BranchCellBank curve branches higher}
  {preparation : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonPreparation original} {target radius :
    Fraction.Rational}

namespace NewtonPreparation.FamilyAreaRequest

variable {request : PrimitiveComparison.NewtonPreparation.FamilyAreaRequest
  preparation target radius}
  {lifted : Meshes.LiftedPuncturedGrid request.single.grid.punctured}
  {excision : Excision.AllHoleExcision request.single.grid lifted}
  {first second : Fin genus} {domains : PuncturedGrid.Face.DomainBanks.FaceDomainBank lifted.frames
    request.single.grid.faces.regulars}

namespace PairedComparison

variable {stage : Nat}
  {cache : PuncturedGrid.RegularDomainMeshes.RegularMeshes.Numerics domains stage}
  {left : PuncturedGrid.TrianglePrimitiveReadings.TriangleReadings (cache.get first) lifted.mesh}
    {right : PuncturedGrid.TrianglePrimitiveReadings.TriangleReadings (cache.get second)
    lifted.mesh}
  {firstSurface : Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample lifted.cutPolygon.patch left.values}
  {secondSurface : Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample lifted.cutPolygon.patch right.values}

variable {prepared :
  PrimitiveComparison.NewtonGrid.AllHoleExcision.OuterPreparations excision}
  {comparison :
  PairedComparison prepared
  first second domains}
  {source :
    PairedComparison.Sample
    comparison left right}

namespace SewnSample.PhysicalSides

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes.RegularMeshes
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest.TwoSheetRequest

variable {sample :
  PairedAnnuli.NewtonPreparation.FamilyAreaRequest.PairedComparison.SewnSample
  source firstSurface secondSurface}
  {cuts : CommonCuts domains} {coarseDepth : Nat}
    {fixed : (sheet : Fin 2) → Preflights domains
    sheet}
  {physicalTarget : Fraction.Rational}
  {physicalRequest : PuncturedGrid.TwoSheetBilinearRequest.TwoSheetRequest (fun sheet =>
    PuncturedGrid.RegularDomainMeshes.RegularMeshes.build domains cuts sheet coarseDepth) fixed
    physicalTarget}

/-- Remaining terms after the actual inner source chords have cancelled.
All inputs are retained surface, side and annular numerical caches. -/
@[expose] def remainingCorrection (entry :
  PhysicalSides.NewtonPreparation.FamilyAreaRequest.PairedComparison.PhysicalTerm
  left right firstSurface secondSurface)
    (perimeters : PuncturedGrid.Matched.FacePerimeters (request := physicalRequest)
      cache.normalize first second) : Gaussian :=
  let raw := fun vertex => (⟨firstSurface.sewn.values vertex, secondSurface.sewn.values vertex⟩ :
    Topology.Polygon.Stokes.PrimitivePoint)
  Annulus.HoleSides.finePerimeter entry.sides perimeters +
    Gaussian.Norm.Sum.Basic.gaussianSum (entry.term.data.balance.inner.word.sources.entries.map (fun route =>
      Topology.Polygon.Stokes.edgeArea (raw lifted.cutPolygon.patch.cut.triangles[route.owner.position.val].first)
        ((raw route.cutEdge.finish).sub (raw route.cutEdge.start)))) +
    entry.term.data.paired.jumpSum + entry.term.data.paired.defectSum + entry.term.data.outer.correction

/-- Simultaneous cancellation on the actual global physical correction.
The exterior and every remaining annular term are displayed explicitly. -/
theorem global_correction_accurate (cached :
  PhysicalSides
  sample)
    (perimeters : PuncturedGrid.Matched.FacePerimeters (request := physicalRequest)
      cache.normalize first second)
    (neighbors : Meshes.PuncturedGridFaces.PuncturedFaces.NeighborBank request.single.grid.faces)
    {global : PuncturedGrid.SewnBilinearRequest.BilinearPreparation lifted.cutPolygon domains first
      second}
    {sewingTarget : Fraction.Rational} {sewingFloor : Nat}
    (sewing : PuncturedGrid.SewnBilinearRequest.BilinearPreparation.Request global sewingTarget
      sewingFloor)
    (later : sewing.index ≤ stage) (bilinear : Topology.Surface.Sewing.Bilinear.Samples firstSurface
      secondSurface) :
    Gaussian.Norm.Basic.normSq (sample.correction +
      (PuncturedGrid.GlobalPerimeterIdentity.FacePerimeters.physicalPerimeter perimeters neighbors
      - PuncturedGrid.CrossingTriangleAreas.physicalTriangleArea neighbors left right) -
      (PuncturedGrid.PhysicalComponentCorrection.physicalComponentCorrection perimeters neighbors
        left right .exterior +
        Gaussian.Norm.Sum.Basic.gaussianSum (cached.entries.map (fun entry =>
          remainingCorrection
          entry perimeters)))) ≤
      (request.single.grid.faces.holes.length : Fraction.Rational) *
        ((request.single.grid.faces.holes.length : Fraction.Rational) * (8 * (8 * (sewing.budget.weight *
          sewing.budget.error)))) := by
  let residual := fun entry :
    PhysicalSides.NewtonPreparation.FamilyAreaRequest.PairedComparison.PhysicalTerm
    left right firstSurface secondSurface =>
    entry.term.data.correction + PuncturedGrid.HoleAreaRemainder.holeAreaRemainder perimeters
      entry.sides.sides -
      remainingCorrection
      entry perimeters
  have bounds : ∀ value ∈ cached.entries.map residual,
      Gaussian.Norm.Basic.normSq value ≤ 8 * (8 * (sewing.budget.weight * sewing.budget.error)) := by
    intro value member
    obtain ⟨entry, _, equal⟩ := Data.List.Map.mem_map.mp member
    rw [← equal]
    exact Annulus.PhysicalRemainder.AnnularSample.correction_add_remainder_accurate
      entry.term.data entry.sides perimeters sewing later bilinear
  have estimate := Gaussian.Norm.Sum.Bounds.normSq_sum_le _ _ bounds
  simp only [List.Map.length_map,
    PhysicalSides.entries_count
    cached, -eq_self, -iff_self] at estimate
  have corrections : Gaussian.Norm.Sum.Basic.gaussianSum (cached.entries.map (fun entry =>
    entry.term.data.correction)) = sample.correction := by
    have terms := congrArg (List.map (fun term :
      PairedAnnuli.NewtonPreparation.FamilyAreaRequest.PairedComparison.AnnularTerm
      left right firstSurface secondSurface => term.data.correction)) cached.terms_eq
    simp only [List.Map.map_map, Function.comp_def, -eq_self, -iff_self] at terms
    exact (congrArg Gaussian.Norm.Sum.Basic.gaussianSum terms).trans sample.correction_eq.symm
  have balance : Gaussian.Norm.Sum.Basic.gaussianSum (cached.entries.map residual) = sample.correction +
      Gaussian.Norm.Sum.Basic.gaussianSum (cached.entries.map (fun entry =>
        PuncturedGrid.HoleAreaRemainder.holeAreaRemainder perimeters entry.sides.sides)) -
      Gaussian.Norm.Sum.Basic.gaussianSum (cached.entries.map (fun entry =>
        remainingCorrection
        entry perimeters)) := by
    rw [← corrections]
    induction cached.entries with
    | nil => change (0 : Gaussian.Basic.Canonical) = 0 + 0 - 0; ring1
    | cons entry tail ih =>
      simp only [List.map_cons, Gaussian.Norm.Sum.Basic.gaussianSum, -eq_self, -iff_self]
      rw [ih]
      dsimp only [residual, -eq_self, -iff_self]
      ring1
  rw [balance] at estimate
  rw

      [PairedComparison.SewnSample.PhysicalSides.physical_correction_eq
    cached perimeters neighbors]
  have cancel (a b c d : Gaussian.Basic.Canonical) : a + (b + c) - (b + d) = a + c - d := by ring1
  rw [cancel]
  exact estimate

end SewnSample.PhysicalSides
end PairedComparison
end NewtonPreparation.FamilyAreaRequest
end Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.PhysicalComparison
