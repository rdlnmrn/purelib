module
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Alternating.Handle.Basic
import Purelib.LinearAlgebra.Alternating.NormalForm.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BoundaryContacts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BoundaryPrimitiveReferences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BoundaryPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.CyclePrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.FaceBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.FamilyTriangles
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PeriodFamilies
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PeriodPrimitiveComparison
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PeriodSegmentBanks
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
public import Purelib.Topology.Surface.Boundary.DualCoordinateBounds
import Purelib.Topology.Surface.Boundary.NormalFormArea
import Purelib.Topology.Surface.Cut.BoundaryWord
import Purelib.Topology.Surface.Cut.IntegralPairing
import Purelib.Topology.Surface.Cut.WordArea
import Purelib.Topology.Surface.Sewing.CenteredSewnSamples
import Purelib.Topology.Surface.Word.ProjectedEdgePairs
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.WordAreaRequests
import Purelib.Topology.Surface.Cut.GeneratorBounds
import Purelib.Topology.Surface.Word.NormalFormMagnitude
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.ContactBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.ContactPeriodRequests
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.Forest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.WordRequests
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Approximation.Budget.WeightedPeriods
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Cut.Patch
import Purelib.Topology.Surface.Sewing.CutCycleChains
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Topology.Surface.Sewing.SewingConnected
import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.Topology.Surface.Sewing.VertexSewing

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Topology.Surface.Boundary

open Purelib.Curves

open Purelib

open Purelib.LinearAlgebra.Alternating

open Purelib.Curves.Hyperelliptic

public section

/-!
# Fixed bounds for actual transformed word readings

The coarse boundary reference and cached dual amplification are prepared
before accuracy. They control the actual retained generator increments and
all computed handle coordinates on every later shared surface.
-/

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NormalFormMagnitude

open Purelib.Topology.Polygon.Stokes

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {source : Differentials.Basic.Differential genus} {boundary :
    BoundaryPrograms.LiftedPuncturedGrid.BoundaryProgram lifted source}
  {segments : PeriodSegmentBanks.SegmentBank boundary.program.period} {differential :
    Fin genus}
  {comparison : Cut.PeriodPrimitiveComparison.PrimitiveBank
    (Cut.FaceBanks.FaceBank.ofSegments boundary.program segments) differential}
  {pairing : Topology.Surface.Word.ProjectedEdgePairs.ProjectedEdgePairing lifted.cutPolygon.patch.cut.vertexLabels
    lifted.cutPolygon.patch.cut.boundary}
  {count : Nat} {programs : Data.Vector
    (Cut.CyclePrograms.CutCycleProgram lifted source) count}

namespace WordAreaBudget

variable {family : Cut.PeriodFamilies.PrimitiveFamily programs comparison.domains
  differential}
  {prepared : BoundaryContacts.BoundaryContactPreparations lifted.cutPolygon.patch
    pairing (Periods.PeriodMatrix.standardDifferential differential) comparison.domains}
  {reference : BoundaryPrimitiveReferences.BoundaryReference boundary comparison
    prepared.prepared}
  {lengthBound : Nat} {pathTarget areaTarget : InverseRootPolynomial.Coordinate}
  {targets : Data.Vector InverseRootPolynomial.Coordinate count} {floor : Nat}

/-- The actual centered generator readings are bounded by four times the retained original boundary reference. -/
theorem word_values_bounded (budget : Cut.WordAreaRequests.WordAreaBudget family
  prepared reference lengthBound pathTarget areaTarget targets floor)
    {minimumStages : Data.Vector Nat count} {requested :
      Cut.PeriodFamilies.PrimitiveFamily.Requested budget.word.request.periods
      minimumStages}
    (sample : Cut.FamilyTriangles.Requested.Sewn requested lifted.cutPolygon.patch)
      (centered : Topology.Surface.Sewing.CenteredSewnSamples.Centered sample.surface)
    {wordData : Topology.Surface.Cut.BoundaryWord.CutBoundaryWord lifted.cutPolygon.patch.cut.vertexLabels
      lifted.cutPolygon.patch.cut.boundary}
    (wordSample : Topology.Surface.Cut.WordArea.CutBoundaryWord.AreaSample wordData centered.energyValues
      (centered.energyValues lifted.cutPolygon.patch.cut.anchor))
    (word_eq : wordData = Topology.Surface.Cut.BoundaryWord.ProjectedEdgePairing.boundaryWord pairing) (index : Fin
      wordData.alphabet.count) :
    PrimitiveAreaBounds.PrimitivePoint.Bounded (wordSample.values index) (4 * reference.bound) := open
      Data in by
  apply Topology.Surface.Cut.GeneratorBounds.CutBoundaryWord.AreaSample.values_bounded wordSample pairing word_eq ?_
    index
  intro edge member
  constructor
  · apply PrimitiveAreaBounds.PrimitivePoint.bounded_of_conjugate (centered.conjugate _)
    rw [centered.right_eq, centered.primitives_eq]
    simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using
      reference.start_bounded budget.reference_later sample.triangles sample.surface edge member
  · apply PrimitiveAreaBounds.PrimitivePoint.bounded_of_conjugate (centered.conjugate _)
    rw [centered.right_eq, centered.primitives_eq]
    simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using
      reference.finish_bounded budget.reference_later sample.triangles sample.surface edge member

/-- The actual transformed normal-form coordinates satisfy the original reference bound amplified by the cached dual
profile. -/
theorem normal_values_bounded (budget : Cut.WordAreaRequests.WordAreaBudget family
  prepared reference lengthBound pathTarget areaTarget targets floor)
    {minimumStages : Data.Vector Nat count} {requested :
      Cut.PeriodFamilies.PrimitiveFamily.Requested budget.word.request.periods
      minimumStages}
    (sample : Cut.FamilyTriangles.Requested.Sewn requested lifted.cutPolygon.patch)
      (centered : Topology.Surface.Sewing.CenteredSewnSamples.Centered sample.surface)
    {wordData : Topology.Surface.Cut.BoundaryWord.CutBoundaryWord lifted.cutPolygon.patch.cut.vertexLabels
      lifted.cutPolygon.patch.cut.boundary}
    (wordSample : Topology.Surface.Cut.WordArea.CutBoundaryWord.AreaSample wordData centered.energyValues
      (centered.energyValues lifted.cutPolygon.patch.cut.anchor))
    (word_eq : wordData = Topology.Surface.Cut.BoundaryWord.ProjectedEdgePairing.boundaryWord pairing)
    {integral : Topology.Surface.Cut.IntegralPairing.CutBoundaryWord wordData} {raw : List
      (Handle.Basic.PivotIndices wordData.alphabet.count)}
    {normal : NormalForm integral.paired raw} (profile :
      Topology.Surface.Boundary.DualCoordinateBounds.DualMagnitude normal.reduction)
    (evaluated : Topology.Surface.Boundary.NormalFormArea normal wordSample.values) (index : Fin
      wordData.alphabet.count) :
    PrimitiveAreaBounds.PrimitivePoint.Bounded (evaluated.points index) (profile.factor * (4 *
      reference.bound)) :=
  open Purelib.Data.Rat in Topology.Surface.Word.NormalFormMagnitude.NormalFormArea.bounded evaluated profile
    (Fraction.Order.Arithmetic.mul_nonneg_direct (by decide) reference.bound_positive.le)
    (Hyperelliptic.Meshes.PuncturedGrid.NormalFormMagnitude.WordAreaBudget.word_values_bounded budget sample centered
      wordSample word_eq) index

end WordAreaBudget
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NormalFormMagnitude
