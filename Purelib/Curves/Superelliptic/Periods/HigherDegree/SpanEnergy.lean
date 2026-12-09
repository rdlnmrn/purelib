module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Cut
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.Energy
public import Purelib.Topology.Surface.Boundary.NormalFormArea
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Cut.Reserve
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.ClockHelpers
import Purelib.Curves.Superelliptic.Periods.HigherDegree.EnergyScaling
import Purelib.Curves.Superelliptic.Periods.HigherDegree.PatchLinearity
public import Purelib.Topology.Surface.DiskClosure.Periods.Sources
import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.ClosedWord.Accuracy
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.ClosedWord.Requests
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Geometry.Rational.Affine.Segment.Directions
import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.Span
import Purelib.Tactic.Ring

/-! # Uniform chart-source span ceilings and pure topological handle-energy assembly -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Algebra.FiniteSum.Fin.Rational (maximum maximum_nonnegative le_maximum)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_nonneg_direct pow_le_pow_direct sq_nonneg_direct)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection
  (coordinateLength coordinateLength_le_of_normSq_le coordinateLength_nonnegative normSq_le_coordinateLength_sq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Topology.Surface.Boundary (NormalFormArea)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (DiskClosure)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation (cornerEnergy)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure (chartBasisCornerValues)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath (ChartSourceFamily)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank SourceEdge)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples (CachedSample)
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
  (closedDiskEnergy_cutBoundary_lower_of_row_losses closedEnergyReserve closedEnergyReserve_half_le
    closedEnergyReserve_positive)

/-- Stage-independent squared-norm ceiling over all directed edges of one `ChartSourceFamily`. -/
public def chartSourceCenterBound {faceCount : Nat} (family : ChartSourceFamily faceCount) : Rational :=
  maximum fun face : Fin faceCount =>
    maximum fun first : Fin 3 =>
      maximum fun last : Fin 3 =>
        (family.2 ⟨face, first, last⟩).val.centerBound

/-- Every directed edge increment of a `ChartSourceFamily` has `normSq ≤ chartSourceCenterBound` at every stage. -/
public theorem chartSourceCenterBound_paid {faceCount : Nat} (family : ChartSourceFamily faceCount)
    (stage : Nat) (face : Fin faceCount) (first last : Fin 3) :
    normSq (family.1 stage face last - family.1 stage face first) ≤ chartSourceCenterBound family := by
  let edge : SourceEdge faceCount := ⟨face, first, last⟩
  have hEq : ((family.2 edge).val.model stage).integralSample = family.1 stage face last - family.1 stage face first :=
    ((family.2 edge).property stage).2
  have hBnd : normSq (family.1 stage face last - family.1 stage face first) ≤ (family.2 edge).val.centerBound := by
    rw [← hEq, normSq_eq_canonical]
    exact (family.2 edge).val.sample_bounded stage
  have h1 := le_maximum (fun l : Fin 3 => (family.2 ⟨face, first, l⟩).val.centerBound) last
  have h2 := le_maximum (fun f1 : Fin 3 => maximum fun l : Fin 3 => (family.2 ⟨face, f1, l⟩).val.centerBound) first
  have h3 := le_maximum (fun fa : Fin faceCount =>
    maximum fun f1 : Fin 3 => maximum fun l : Fin 3 => (family.2 ⟨fa, f1, l⟩).val.centerBound) face
  exact hBnd.trans (h1.trans (h2.trans h3))

/-- Stage-independent `coordinateLength` ceiling over all basis differentials and all faces of a closed surface. -/
public def closedBasisSpan
    {vertices finiteVertices sourceCount capCount diskCount g : Nat}
    {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
    {selected remaining : List (List (OrientedEdge vertices))}
    {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
    (_finite : FamilyPreparation surface embed selected remaining capCount triangles)
    {words : Fin diskCount → List (OrientedEdge finiteVertices)}
    (_closed : DiskClosure _finite.attachment.indexed.triangulation words)
    (ordSources : Fin g → ChartSourceFamily sourceCount)
    (capSources : Fin g → (row : Fin capCount) → ChartSourceFamily (triangles row).length)
    (diskSources : Fin g → (row : Fin diskCount) → ChartSourceFamily (_closed.1.get row).1.length) : Rational :=
  let mOrd := maximum fun j : Fin g => chartSourceCenterBound (ordSources j)
  let mCap := maximum fun j : Fin g => maximum fun row : Fin capCount => chartSourceCenterBound (capSources j row)
  let mDisk := maximum fun j : Fin g => maximum fun row : Fin diskCount => chartSourceCenterBound (diskSources j row)
  1 + 2 * max mOrd (max mCap mDisk)

/-- Every basis corner increment on the closed surface obeys `closedBasisSpan` uniformly in `stage` and `j`. -/
public theorem closedBasisSpan_paid
    {vertices finiteVertices sourceCount capCount diskCount g : Nat}
    {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
    {selected remaining : List (List (OrientedEdge vertices))}
    {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
    (finite : FamilyPreparation surface embed selected remaining capCount triangles)
    {words : Fin diskCount → List (OrientedEdge finiteVertices)}
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    (ordSources : Fin g → ChartSourceFamily sourceCount)
    (capSources : Fin g → (row : Fin capCount) → ChartSourceFamily (triangles row).length)
    (diskSources : Fin g → (row : Fin diskCount) → ChartSourceFamily (closed.1.get row).1.length)
    (stage : Nat) (j : Fin g) (face : Fin closed.2.val.attachment.triangles.length) (first last : Fin 3) :
    coordinateLength
      (chartBasisCornerValues finite closed ordSources capSources diskSources stage j face last -
        chartBasisCornerValues finite closed ordSources capSources diskSources stage j face first) ≤
      closedBasisSpan finite closed ordSources capSources diskSources := by
  let mOrd := maximum fun i : Fin g => chartSourceCenterBound (ordSources i)
  let mCap := maximum fun i : Fin g => maximum fun row : Fin capCount => chartSourceCenterBound (capSources i row)
  let mDisk := maximum fun i : Fin g => maximum fun row : Fin diskCount => chartSourceCenterBound (diskSources i row)
  let M := max mOrd (max mCap mDisk)
  have hNorm :
      normSq (chartBasisCornerValues finite closed ordSources capSources diskSources stage j face last -
        chartBasisCornerValues finite closed ordSources capSources diskSources stage j face first) ≤ M := by
    let edge : SourceEdge closed.2.val.attachment.triangles.length := ⟨face, first, last⟩
    change normSq (edge.increment (chartBasisCornerValues finite closed ordSources capSources diskSources stage j)) ≤ M
    rw [closed.2.val.readSource_increment _ _ edge]
    cases (closed.2.val.readSource edge).val with
    | inl finEdge =>
      dsimp only
      rw [finite.readSource_increment _ _ finEdge]
      cases (finite.readSource finEdge).val with
      | inl ordEdge =>
        dsimp only
        exact (chartSourceCenterBound_paid (ordSources j) stage ordEdge.source ordEdge.first ordEdge.last).trans
          ((le_maximum (fun i : Fin g => chartSourceCenterBound (ordSources i)) j).trans
            (Basic.le_max_left mOrd _))
      | inr capEdge =>
        dsimp only
        exact (chartSourceCenterBound_paid (capSources j capEdge.1) stage
            capEdge.2.source capEdge.2.first capEdge.2.last).trans
          (((le_maximum (fun row : Fin capCount => chartSourceCenterBound (capSources j row)) capEdge.1).trans
            (le_maximum (fun i : Fin g => maximum fun row : Fin capCount =>
              chartSourceCenterBound (capSources i row)) j)).trans
            ((Basic.le_max_left mCap mDisk).trans (Basic.le_max_right mOrd _)))
    | inr diskEdge =>
      dsimp only
      exact (chartSourceCenterBound_paid (diskSources j diskEdge.1) stage
          diskEdge.2.source diskEdge.2.first diskEdge.2.last).trans
        (((le_maximum (fun row : Fin diskCount => chartSourceCenterBound (diskSources j row)) diskEdge.1).trans
          (le_maximum (fun i : Fin g => maximum fun row : Fin diskCount =>
            chartSourceCenterBound (diskSources i row)) j)).trans
          ((Basic.le_max_right mCap mDisk).trans (Basic.le_max_right mOrd _)))
  exact (coordinateLength_le_of_normSq_le _ hNorm).trans_eq (by unfold closedBasisSpan; ring1)

/-- Uniform `coordinateLength` ceiling for any normalized linear combination (`∀ j, normSq (c j) ≤ 2`). -/
public def normalizedCombinationSpan (g : Nat) (basisSpan : Rational) : Rational :=
  1 + 4 * (g : Rational) * ((g : Rational) * basisSpan ^ 2)

/-- Any linear combination of basis corner values with `∀ j, normSq (c j) ≤ 2` obeys `normalizedCombinationSpan`. -/
public theorem normalizedCombinationSpan_paid {faceCount g : Nat}
    {basisValues : Fin g → Fin faceCount → PrimitiveValues 3}
    {basisSpan : Rational}
    (basisPaid : ∀ j face first last, coordinateLength (basisValues j face last - basisValues j face first) ≤ basisSpan)
    {c : GaussianVector g} (unit : ∀ j, normSq (c j) ≤ 2)
    (combValues : Fin faceCount → PrimitiveValues 3)
    (combLinear : ∀ face first last,
      combValues face last - combValues face first =
        sumFin fun j : Fin g => c j * (basisValues j face last - basisValues j face first))
    (face : Fin faceCount) (first last : Fin 3) :
    coordinateLength (combValues face last - combValues face first) ≤ normalizedCombinationSpan g basisSpan := by
  have hLin := coordinateLength_linear_le unit (combValues face last - combValues face first)
    (fun j => basisValues j face last - basisValues j face first) (fun _ => basisSpan)
    (combLinear face first last) (fun j => basisPaid j face first last)
  have hConst : sumFin (fun _ : Fin g => basisSpan ^ 2) = (g : Rational) * basisSpan ^ 2 :=
    sumFin_const_rat g (basisSpan ^ 2)
  exact hLin.trans_eq (congrArg (fun s => 1 + 4 * (g : Rational) * s) hConst)

/-- Pure topological handle-energy lower bound from ordinary, cap, and disk reserves and one uniform span ceiling. -/
public theorem closedHandleEnergy_of_regionBounds
    {vertices finiteVertices sourceCount capCount diskCount : Nat}
    {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
    {selected remaining : List (List (OrientedEdge vertices))}
    {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
    (finite : FamilyPreparation surface embed selected remaining capCount triangles)
    {words : Fin diskCount → List (OrientedEdge finiteVertices)}
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SinglePolygon forest)
    (ordinaryValues : Fin sourceCount → PrimitiveValues 3)
    (capValues : (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    (diskValues : (row : Fin diskCount) → Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (ordinaryFloor : Rational) (positive : 0 < ordinaryFloor)
    (capLoss : Fin capCount → Rational) (diskLoss : Fin diskCount → Rational)
    (ordinaryPaid : ordinaryFloor ≤ sumFin (fun face => cornerEnergy (ordinaryValues face)))
    (capPaid : ∀ row, -capLoss row ≤ sumFin (fun face => cornerEnergy (capValues row face)))
    (diskPaid : ∀ row, -diskLoss row ≤ sumFin (fun face => cornerEnergy (diskValues row face)))
    (capsCovered : sumFin capLoss ≤ closedEnergyReserve ordinaryFloor)
    (disksCovered : sumFin diskLoss ≤ closedEnergyReserve ordinaryFloor)
    {uniformSpan : Rational}
    (spanPaid :
      let values := closed.2.val.cornerValues (finite.cornerValues ordinaryValues capValues) diskValues
      ∀ face first last, coordinateLength (values face last - values face first) ≤ uniformSpan) :
    let values := closed.2.val.cornerValues (finite.cornerValues ordinaryValues capValues) diskValues
    let sample := CachedSample.build polygon.patch values
    let reserve := closedEnergyReserve ordinaryFloor
    let reservePos := closedEnergyReserve_positive positive
    let req := polygon.patch.prepareRelativeHandleRequests uniformSpan reserve reserve reservePos reservePos
    ∀ {word : ClosedCutWord polygon.patch.cut.vertexLabels polygon.patch.cut.boundary}
      (normal : word.Normalization)
      (area : WordArea.CutBoundaryWord.AreaSample word.word sample.energyValues
        (sample.energyValues polygon.patch.cut.anchor))
      (evaluated : NormalFormArea normal.2.normal area.values)
      (contacts : BoundaryContactBank polygon.patch.cut word.pairing)
      (bank : ContactBank polygon.patch.assembly),
      bank.totalMismatch values ≤ min req.1.sewing.tolerance req.2.tolerance →
      (∀ idx, (contacts.entries.get idx).contact.mismatch values ≤ req.2.tolerance) →
      ordinaryFloor / 2 < (2 * evaluated.area).im / 4 := by
  intro values sample reserve reservePos req word normal area evaluated contacts bank paid matched
  have localBound (face : Fin closed.2.val.attachment.triangles.length) (corner : Fin 3) :
      normSq (values face corner - values face 0) ≤ uniformSpan ^ 2 := by
    have hLen := spanPaid face 0 corner
    exact (normSq_le_coordinateLength_sq _).trans
      (pow_le_pow_direct (coordinateLength_nonnegative _) hLen 2)
  have vertBound (vertex : Fin polygon.patch.cut.count) :
      normSq (sample.sewn.values vertex - sample.sewn.values polygon.patch.cut.anchor) ≤
        ((polygon.patch.faceIndices.length : Rational) * uniformSpan) ^ 2 :=
    CachedSample.build_relative_normSq_le (patch := polygon.patch) (localValues := values) spanPaid vertex
  have measured := closedDiskEnergy_cutBoundary_lower_of_row_losses finite closed polygon diskValues
    ordinaryValues capValues ordinaryFloor capLoss ordinaryPaid capPaid diskLoss diskPaid
    sample bank req.1 localBound (paid.trans (Basic.min_le_left _ _)) reservePos
  have handles := sample.boundary_handles_quarterIm_lower_relative normal area evaluated contacts bank
    reservePos (sq_nonneg_direct _) req.2 (paid.trans (Basic.min_le_right _ _)) matched vertBound measured
  exact (closedEnergyReserve_half_le capsCovered disksCovered).trans_lt handles

end Purelib.Curves.Superelliptic.Periods.HigherDegree
