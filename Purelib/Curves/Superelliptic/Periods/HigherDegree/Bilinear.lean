module

import Purelib.Approximation.Matrix.Operational.Bilinear
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Energy
import Purelib.Topology.Surface.Sewing.Bilinear.Samples.ClosedWord.Magnitude
import Purelib.Topology.Surface.Sewing.Bilinear.Samples.ClosedWord.Residual
import Purelib.Topology.Surface.Boundary.WeightedRowBudgets
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Topology.Surface.Boundary.DualCoordinateBounds
import Purelib.Topology.Surface.Sewing.Bilinear.Samples.ClosedWord.Named

open Purelib.Topology.Surface.Boundary

/-! # First Riemann bilinear relation and normalized period-matrix symmetry -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Approximation.Budget.VanishingSamples (ZeroSample)
open Purelib.Topology.Surface.Boundary.WeightedRowBudgets (CoefficientRows)
open Purelib.Approximation.Matrix.Operational.Bilinear (prepareNormalizedSymmetry)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
  (MatrixEquivalent NamedMatrix matrixMul transpose)
open Purelib.Approximation.Matrix.Operational.Named.NamedMatrix (periodRelation_of_pairingZeroSamples)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle triangleWedgeArea)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Boundary.DualCoordinateBounds (DualMagnitude)
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.Bilinear.Samples
  (namedPairingZeroSample_of_contactTotals paired_magnitudes_of_spans pairingEntryTarget
    pairingEntryTarget_positive pairingMagnitude pairingMagnitude_nonnegative preparePairingCutRequests)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewnEnergyBoundary (prepareNamedMatrixComparison)
open Purelib.Topology.Surface.Sewing.SewnEnergyCombination (EnergySurfaces)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples (CachedSample)

/-- Build one finite zero reading of the synchronized A/B pairing residual from a source-wedge witness. -/
private def pairingZeroSample_of_sourceWedge
    {vertexCount faceCount g : Nat}
    {faces : Fin faceCount → OrientedTriangle vertexCount}
    {forest : SewingForest faces} (polygon : SinglePolygon forest)
    (cycles : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
      polygon.patch.cut.anchor)
    (count : cycles.2.1.2.pivots.length = g)
    (basisAt : Nat → Fin g → Fin faceCount → PrimitiveValues 3)
    (energy : HigherDegreeEnergyPackage cycles count basisAt)
    (bank : ContactBank polygon.patch.assembly)
    (contacts : BoundaryContactBank polygon.patch.cut cycles.1.pairing)
    (basisMismatch : ∀ stage (j : Fin g), bank.totalMismatch (basisAt stage j) ≤ quarterRadius 1 stage)
    (basisExposed : ∀ stage (j : Fin g) (index : Fin cycles.1.pairing.pairs.length),
      (contacts.entries.get index).contact.mismatch (basisAt stage j) ≤ quarterRadius 1 stage)
    (basisSpan : Rational)
    (basisSpanPaid : ∀ stage (j : Fin g) face first last,
      coordinateLength (basisAt stage j face last - basisAt stage j face first) ≤ basisSpan)
    (sourceWedgeSmall : ∀ (first last : Fin g) (target : Rational), 0 < target → ∀ floor : Nat,
      { stage : Nat // floor ≤ stage ∧
        normSq (sumFin fun face => triangleWedgeArea
          ⟨basisAt stage first face 0, basisAt stage last face 0⟩
          ⟨basisAt stage first face 1, basisAt stage last face 1⟩
          ⟨basisAt stage first face 2, basisAt stage last face 2⟩) < (target / 4) / 4 })
    (first last : Fin g) (target : Rational) (positive : 0 < target) (floor : Nat) :
    ZeroSample (NamedMatrix.synchronizedPairingResidual energy.aMatrix energy.bMatrix first last)
      target floor := by
  let dual := DualMagnitude.build cycles.2.1.2.normal.reduction
  let magnitude := pairingMagnitude polygon.patch.faceIndices.length basisSpan dual.factor
  have magNonneg : 0 ≤ magnitude := pairingMagnitude_nonnegative _ _ _
  let coeffProfile := CoefficientRows.build cycles.2.2.2.val
  let req := preparePairingCutRequests cycles coeffProfile magnitude target magNonneg positive
  let budget := req.1
  let sewing := req.2.1
  let word := req.2.2
  have quarterPos : 0 < target / 4 := Data.Rat.Bounds.Quarter.quarter_pos positive
  have eighthPos : 0 < (target / 4) / 2 := Field.div_pos_direct quarterPos (by decide)
  let entryTarget := pairingEntryTarget g energy.bounds.magnitude ((target / 4) / 2)
  have entryTargetPos : 0 < entryTarget :=
    pairingEntryTarget_positive g energy.bounds.magnitude_nonnegative eighthPos
  let sel := prepareNamedMatrixComparison cycles energy.weights energy.models energy.rates
    floor entryTarget entryTargetPos
  let minTol := min sewing.tolerance word.tolerance
  have minTolPos : 0 < minTol := Basic.lt_min sewing.tolerance_positive word.tolerance_positive
  let contactSel := Selection.build (1 : Rational) (by decide) sel.stage minTol minTolPos
  let chosen := sourceWedgeSmall first last target positive contactSel.stage
  let stage := chosen.val
  have hContactLe : contactSel.stage ≤ stage := chosen.property.1
  have hSelLe : sel.stage ≤ stage := contactSel.lower.trans hContactLe
  have hQuarterLe : quarterRadius 1 stage ≤ minTol :=
    (quarterRadius_antitone (by decide) hContactLe).trans contactSel.accurate.le
  let surfaces := EnergySurfaces.build polygon.patch (basisAt stage)
  have hGet (j : Fin g) : surfaces.get j = CachedSample.build polygon.patch (basisAt stage j) :=
    Data.Vector.DependentVector.ofFn_get _ j
  let sample := Topology.Surface.Sewing.Bilinear.Samples.build (surfaces.get first) (surfaces.get last)
  let reading := cycles.2.2.samplePrimitive cycles.2.1
    (WordArea.CutBoundaryWord.AreaSample.build cycles.1.word sample.values (sample.values polygon.patch.cut.anchor))
  let rows := cycles.2.2.sampleIncrementRows reading
  let sampleCached : Topology.Surface.Sewing.Bilinear.Samples
      (CachedSample.build polygon.patch (basisAt stage first))
      (CachedSample.build polygon.patch (basisAt stage last)) :=
    Topology.Surface.Sewing.Bilinear.Samples.build
      (CachedSample.build polygon.patch (basisAt stage first))
      (CachedSample.build polygon.patch (basisAt stage last))
  have hSampleEq : ∀ v, sample.values v = sampleCached.values v := fun v => by
    rw [sample.values_eq v, sampleCached.values_eq v, hGet first, hGet last]
  have hReadingMags :
      (∀ face (corner : Fin 3), PrimitiveAreaBounds.PrimitivePoint.Bounded
        ⟨basisAt stage first face corner - basisAt stage first face 0,
          basisAt stage last face corner - basisAt stage last face 0⟩ magnitude) ∧
      (∀ vertex, PrimitiveAreaBounds.PrimitivePoint.Bounded
        ((sample.values vertex).sub (sample.values polygon.patch.cut.anchor)) magnitude) ∧
      (∀ row, PrimitiveAreaBounds.PrimitivePoint.Bounded
        (reading.normalArea.points row) magnitude) := by
    let readCached := cycles.2.2.samplePrimitive cycles.2.1
      (WordArea.CutBoundaryWord.AreaSample.build cycles.1.word sampleCached.values
        (sampleCached.values polygon.patch.cut.anchor))
    have hMags := paired_magnitudes_of_spans sampleCached cycles readCached dual
      (basisSpanPaid stage first) (basisSpanPaid stage last)
    refine ⟨hMags.1, fun v => ?_, fun row => ?_⟩
    · rw [hSampleEq v, hSampleEq polygon.patch.cut.anchor]
      exact hMags.2.1 v
    · have hGenEq : reading.wordArea.values = readCached.wordArea.values := by
        rw [reading.wordArea.values_eq, readCached.wordArea.values_eq]
        refine Data.Vector.Basic.vector_ext fun chord => ?_
        unfold WordArea.CutBoundaryWord.generatorValues
        rw [Data.Vector.Basic.vectorOfFn_apply, Data.Vector.Basic.vectorOfFn_apply,
          hSampleEq _, hSampleEq _]
      have hPtsEq : reading.normalArea.points = readCached.normalArea.points := by
        rw [reading.normalArea.points_eq, readCached.normalArea.points_eq,
          reading.normalArea.left_eq, readCached.normalArea.left_eq,
          reading.normalArea.right_eq, readCached.normalArea.right_eq, hGenEq]
      rw [hPtsEq]
      exact hMags.2.2 row
  exact namedPairingZeroSample_of_contactTotals polygon surfaces first last sample cycles count reading rows
    coeffProfile energy.weights energy.models ⟨(energy.aMatrix, energy.bMatrix), energy.names_eq⟩
    energy.rates energy.bounds positive sel hSelLe (energy.chordPaid stage)
    budget sewing word bank contacts
    ((basisMismatch stage first).trans hQuarterLe)
    ((basisMismatch stage last).trans hQuarterLe)
    (fun idx => (basisExposed stage first idx).trans (hQuarterLe.trans (Basic.min_le_right _ _)))
    (fun idx => (basisExposed stage last idx).trans (hQuarterLe.trans (Basic.min_le_right _ _)))
    hReadingMags.1 hReadingMags.2.1 hReadingMags.2.2 chosen.property.2

/-- First Riemann bilinear relation `A Bᵀ = B Aᵀ` from vanishing source-wedge sums. -/
public def higherDegree_periodRelation
    {vertexCount faceCount g : Nat}
    {faces : Fin faceCount → OrientedTriangle vertexCount}
    {forest : SewingForest faces} (polygon : SinglePolygon forest)
    (cycles : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
      polygon.patch.cut.anchor)
    (count : cycles.2.1.2.pivots.length = g)
    (basisAt : Nat → Fin g → Fin faceCount → PrimitiveValues 3)
    (energy : HigherDegreeEnergyPackage cycles count basisAt)
    (bank : ContactBank polygon.patch.assembly)
    (contacts : BoundaryContactBank polygon.patch.cut cycles.1.pairing)
    (basisMismatch : ∀ stage (j : Fin g), bank.totalMismatch (basisAt stage j) ≤ quarterRadius 1 stage)
    (basisExposed : ∀ stage (j : Fin g) (index : Fin cycles.1.pairing.pairs.length),
      (contacts.entries.get index).contact.mismatch (basisAt stage j) ≤ quarterRadius 1 stage)
    (basisSpan : Rational)
    (basisSpanPaid : ∀ stage (j : Fin g) face first last,
      coordinateLength (basisAt stage j face last - basisAt stage j face first) ≤ basisSpan)
    (sourceWedgeSmall : ∀ (first last : Fin g) (target : Rational), 0 < target → ∀ floor : Nat,
      { stage : Nat // floor ≤ stage ∧
        normSq (sumFin fun face => triangleWedgeArea
          ⟨basisAt stage first face 0, basisAt stage last face 0⟩
          ⟨basisAt stage first face 1, basisAt stage last face 1⟩
          ⟨basisAt stage first face 2, basisAt stage last face 2⟩) < (target / 4) / 4 }) :
    MatrixEquivalent (matrixMul energy.aMatrix (transpose energy.bMatrix))
      (matrixMul energy.bMatrix (transpose energy.aMatrix)) :=
  periodRelation_of_pairingZeroSamples energy.aMatrix energy.bMatrix
    (pairingZeroSample_of_sourceWedge polygon cycles count basisAt energy bank contacts
      basisMismatch basisExposed basisSpan basisSpanPaid sourceWedgeSmall)

/-- Operational symmetry `Ω = Ωᵀ` of the normalized period matrix from the first bilinear relation. -/
public def higherDegree_omega_symmetric
    {vertexCount faceCount g : Nat}
    {faces : Fin faceCount → OrientedTriangle vertexCount}
    {forest : SewingForest faces} (polygon : SinglePolygon forest)
    (cycles : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
      polygon.patch.cut.anchor)
    (count : cycles.2.1.2.pivots.length = g)
    (basisAt : Nat → Fin g → Fin faceCount → PrimitiveValues 3)
    (energy : HigherDegreeEnergyPackage cycles count basisAt)
    (periodRelation : MatrixEquivalent (matrixMul energy.aMatrix (transpose energy.bMatrix))
      (matrixMul energy.bMatrix (transpose energy.aMatrix))) :
    MatrixEquivalent energy.omega (transpose energy.omega) := by
  let sym := prepareNormalizedSymmetry energy.aMatrix energy.bMatrix energy.aInverse periodRelation
  have hEq : sym.1.val = energy.omega := sym.1.property.trans energy.omega_eq.symm
  exact hEq ▸ sym.2

end Purelib.Curves.Superelliptic.Periods.HigherDegree
