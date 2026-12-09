module

public import Purelib.Topology.Surface.Sewing.SewnFaceAreaComparison
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.ContactAccounting
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.Filter
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Geometry.Grid.CellBoundary

/-! # Boundary area of one sewn patch covering every original face -/

namespace Purelib.Topology.Surface.Sewing.SewnFaceAreaComparison

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Integration.Surface.Sewn.Selection.Basic.SewnPrimitiveFaces.CachedSample (FaceSelection)
open Purelib.Polynomial.Geometry.Grid
open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (Coordinate FaceTrace)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples (CachedSample)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)

namespace FaceAreaRequest

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {values : Fin faceCount → PrimitiveValues 3} {patch : SewnPatch faces}
  {magnitude target : Coordinate}

/-- Control the retained boundary-area discrepancy by paying the actual ordered contact mismatches.

A complete source coverage permutation identifies the local side of the
comparison with the sum of all original triangle corner areas. The sewn
side reads the same retained sample and its exact cut boundary area.
-/
public theorem boundary_accurate_of_contactTotal
    (request : FaceAreaRequest patch.assembly magnitude target) (sample : CachedSample patch values)
    (coverage : List.Perm patch.faceIndices (List.ofFn fun index : Fin faceCount => index))
    (bank : ContactBank patch.assembly)
    (bounded : ∀ source index, normSq (values source index - values source 0) ≤ magnitude)
    (paid : bank.totalMismatch values ≤ request.sewing.tolerance) :
    normSq (sample.boundaryArea - sumFin (fun source => localTriangleArea (values source))) < target := by
  let selected := FaceSelection.build sample (fun _ => true)
  let localArea := FaceSelection.LocalArea.build selected
  let localValue := fun source => localTriangleArea (values source)
  have sewnRead : selected.area = sample.boundaryArea := by
    let remaining := FaceSelection.build sample (fun _ => false)
    have empty : remaining.area = 0 := by
      rw [remaining.area_readback, Filter.filter_false]
      rfl
    have total := selected.partition remaining
    rw [empty, Purelib.Data.Gaussian.Basic.add_zero] at total
    exact total
  have localRead : localArea.value = sumFin localValue := by
    rw [localArea.value_eq, selected.traces_eq, CellBoundary.sumValues_filter]
    change CellBoundary.sumValues (fun trace : FaceTrace values sample.sewn.values =>
      localValue trace.source) sample.faces.entries = _
    rw [← CellBoundary.sumValues_map localValue FaceTrace.source, sample.faces.sources_eq]
    exact (CellBoundary.sumValues_perm localValue coverage).trans (CellBoundary.sumValues_ofFn localValue)
  have comparison := request.accurate_of_totalErrors sample selected localArea bounded
    (sample.accurate_of_contactTotal bank request.sewing paid)
  exact (congrArg₂ (fun actual reference => normSq (actual - reference)) sewnRead localRead) ▸ comparison

end FaceAreaRequest
end Purelib.Topology.Surface.Sewing.SewnFaceAreaComparison
