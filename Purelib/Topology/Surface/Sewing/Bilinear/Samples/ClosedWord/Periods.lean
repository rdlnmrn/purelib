module

public import Purelib.Topology.Surface.Sewing.Bilinear.Samples.ClosedWord
public import Purelib.Topology.Surface.Sewing.SewnEnergyBoundary.PeriodMatrix
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Surface.Boundary.HandleAreaBounds
import Purelib.Topology.Surface.Sewing.CutCycleChains
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Bilinear area of the original closed-cut period matrices -/

namespace Purelib.Topology.Surface.Sewing.Bilinear.Samples

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_congr_size)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Data.Gaussian.Norm.Sum.Indexed (sumFin_eq_gaussianSum)
open Purelib.Data.List.OfFn.Basic (ofFn_map_cast)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle PrimitivePoint edgeArea)
open Purelib.Topology.Surface.Boundary.HandleAreaBounds (sampledHandleArea)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing.CutCycleChains (CutCycleChain)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnEnergyBoundary
  (sampleClosedCutMatrices sampleClosedCutMatrices_entry)
open Purelib.Topology.Surface.Sewing.SewnEnergyCombination (EnergySurfaces)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples (CachedSample)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)
open Purelib.Topology.Surface.Sewing

variable {vertexCount faceCount dimension : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {patch : SewnPatch faces} {leftLocal rightLocal : Fin faceCount → PrimitiveValues 3}
  {left : CachedSample patch leftLocal} {right : CachedSample patch rightLocal}

/-- A chain reads the two original scalar periods from the retained paired sample. -/
private theorem chain_increment (sample : Samples left right)
    (chain : CutCycleChain patch.cut.vertexLabels
      (patch.cut.boundary.map (VertexSewing.OrientedEdge.map patch.cut.vertexLabels))) :
    chain.increment sample.values =
      ⟨(chain.increment left.energyValues).right, (chain.increment right.energyValues).right⟩ := by
  have first (index : Fin chain.count) :
      ((chain.cycles index).increment sample.values).left =
        left.sewn.values (chain.cycles index).finish - left.sewn.values (chain.cycles index).start := by
    let cycle := chain.cycles index
    exact (congrArg PrimitivePoint.left (cycle.increment_eq sample.values)).trans
      (sample.increment_left ⟨cycle.start, cycle.finish⟩)
  have last (index : Fin chain.count) :
      ((chain.cycles index).increment sample.values).right =
        right.sewn.values (chain.cycles index).finish - right.sewn.values (chain.cycles index).start := by
    let cycle := chain.cycles index
    exact (congrArg PrimitivePoint.right (cycle.increment_eq sample.values)).trans
      (sample.increment_right ⟨cycle.start, cycle.finish⟩)
  have firstSum : (chain.increment sample.values).left = (chain.increment left.energyValues).right :=
    (sumFin_congr (fun index => congrArg ((chain.weights index : Canonical) * ·) (first index))).trans
      (left.cycleIncrement_right chain).symm
  have lastSum : (chain.increment sample.values).right = (chain.increment right.energyValues).right :=
    (sumFin_congr (fun index => congrArg ((chain.weights index : Canonical) * ·) (last index))).trans
      (right.cycleIncrement_right chain).symm
  exact congrArg₂ PrimitivePoint.mk firstSum lastSum

variable {localValues : Fin dimension → Fin faceCount → PrimitiveValues 3}

/-- The paired area on the saved closed cut is the finite skew product of the same basis matrices.

Both basis indices read the same A/B matrix banks used for signed energy.
The two primitive channels are those of the original paired sample,
while the pivot transport changes only the bounded column index.
-/
public theorem area_eq_sampleClosedCutMatrices (surfaces : EnergySurfaces patch localValues)
    (first last : Fin dimension) (sample : Samples (surfaces.get first) (surfaces.get last))
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (count : prepared.2.1.2.pivots.length = dimension)
    {reading : prepared.2.2.PrimitiveSample sample.values} (rows : prepared.2.2.IncrementRows reading) :
    let matrices := sampleClosedCutMatrices surfaces prepared count
    rows.area prepared.2.1 = sumFin (fun cycle =>
      matrices.1 first cycle * matrices.2 last cycle - matrices.2 first cycle * matrices.1 last cycle) := by
  intro matrices
  let pivots := prepared.2.1.2.pivots
  let value := fun pivot => edgeArea (rows.first pivot) (rows.last pivot)
  let term (cycle : Fin dimension) :=
    matrices.1 first cycle * matrices.2 last cycle - matrices.2 first cycle * matrices.1 last cycle
  have each (index : Fin pivots.length) : value (pivots[index.val]'index.isLt) = term (Fin.cast count index) := by
    let pivot := pivots[index.val]'index.isLt
    let cycle := Fin.cast count index
    let handles := prepared.2.2.handle index
    have position : Fin.cast count.symm cycle = index := Fin.ext rfl
    have read (basis : Fin dimension) :
        (matrices.1 basis cycle, matrices.2 basis cycle) =
          ((handles.1.increment (surfaces.get basis).energyValues).right,
            (handles.2.increment (surfaces.get basis).energyValues).right) := by
      have entry := sampleClosedCutMatrices_entry surfaces prepared count basis cycle
      exact entry.trans ((congrArg
        (fun current => ((surfaces.get basis).sampleClosedCutPeriods prepared).val current) position).trans
          (((surfaces.get basis).sampleClosedCutPeriods prepared).property index))
    have cached := rows.handle_eq index
    have firstRead : rows.first pivot = ⟨matrices.1 first cycle, matrices.1 last cycle⟩ :=
      cached.1.symm.trans ((sample.chain_increment handles.1).trans
        (congrArg₂ PrimitivePoint.mk (congrArg Prod.fst (read first)).symm (congrArg Prod.fst (read last)).symm))
    have lastRead : rows.last pivot = ⟨matrices.2 first cycle, matrices.2 last cycle⟩ :=
      cached.2.symm.trans ((sample.chain_increment handles.2).trans
        (congrArg₂ PrimitivePoint.mk (congrArg Prod.snd (read first)).symm (congrArg Prod.snd (read last)).symm))
    exact congrArg₂ edgeArea firstRead lastRead
  calc
    rows.area prepared.2.1 = sumFin (fun index : Fin pivots.length => value (pivots[index.val]'index.isLt)) := by
      rw [rows.area_eq, sampledHandleArea]
      change gaussianSum (pivots.map value) = _
      rw [← ofFn_map_cast pivots rfl value, ← sumFin_eq_gaussianSum]
      exact sumFin_congr (fun _ => rfl)
    _ = sumFin term := sumFin_congr_size count _ _ (fun index cycle same =>
      (each index).trans (congrArg term (Fin.ext same)))

end Purelib.Topology.Surface.Sewing.Bilinear.Samples
