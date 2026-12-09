module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Approximation.Gaussian.Budget.Aggregate
public import Purelib.Approximation.Rational.Budget.Aggregate
public import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Integration.Energy.Polygon

import Purelib.CCL.Calculus.WeightedAggregateBudget
import Purelib.Polynomial.Geometry.Grid.CellBoundary
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Cut.Patch
public import Purelib.Integration.Surface.Sewn.Selection.Basic
import Purelib.Topology.Surface.Boundary.HandleAreaBounds
import Purelib.Riemann.Readings.PrimitiveAreaBounds
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveRequests
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples
import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Data.Rat.Fraction.Field
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Data.Rat.Fraction.Order.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Group.Defs
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Mathlib.Data.Int.Cast.Defs
import Purelib.Tactic.Ring
import Purelib.Data.List.Filter
import Purelib.Data.List.Membership

open Purelib.Algebra.FiniteSum.Rational

open Purelib.Approximation.Gaussian

open Purelib.Approximation.Rational.Budget

open Purelib.CCL.Calculus

open Purelib.Data

open Purelib.Data.Gaussian.Norm.Basic

open Purelib.Data.List

open Purelib.Data.Rat

open Purelib.Integration.Energy

open Purelib.Integration.Surface.Sewn.Selection.Basic.SewnPrimitiveFaces

open Purelib.Polynomial.Geometry.Grid

open Purelib.Riemann.Readings.PrimitiveAreaBounds

open Purelib.Topology.Polygon

open Purelib.Topology.Polygon.Stokes

open Purelib.Topology.Surface.Boundary.HandleAreaBounds

open Purelib.Topology.Surface.Cut

open Purelib.Topology.Surface.Cut.Patch

open Purelib.Topology.Surface.Sewing

open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces

open Purelib.Topology.Surface.Sewing.SewnPrimitiveRequests

@[expose] public section

/-!
# Requested local-area comparison on actual selected cut triangles

Only normalized corner increments enter the estimate. All inherited sewing
errors are retained, and the finite request pays the entire assembly count,
including both factors in the squared norm of the area sum. No sign or
positivity is assumed for an individual triangle's area.
-/

namespace Purelib.Topology.Surface.Sewing.SewnFaceAreaComparison

open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle PrimitivePoint edgeArea edgeListArea
  triangleWedgeArea)
open Purelib.Data.Gaussian.Basic (Canonical)

open Purelib.Data.Gaussian.Basic.Canonical
open _root_.Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum)
open Purelib.Polynomial.Geometry.Grid.CellBoundary (sumValues)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (Coordinate FaceTrace FaceBank)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples (CachedSample)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveRequests (LocalAccuracy Request)
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Integration.Energy.Polygon (energyPrimitivePoint)

/-- Evaluate the Hermitian primitive wedge area of one original three-corner local reading. -/
def localTriangleArea (values : PrimitiveValues 3) : Canonical :=
  triangleWedgeArea (energyPrimitivePoint (values 0)) (energyPrimitivePoint (values 1))
    (energyPrimitivePoint (values 2))

/-- The local-area value is the wedge of the three original ordered primitive corners. -/
theorem localTriangleArea_eq (values : PrimitiveValues 3) :
    localTriangleArea values = triangleWedgeArea (energyPrimitivePoint (values 0)) (energyPrimitivePoint (values 1))
      (energyPrimitivePoint (values 2)) := (rfl)

/-- The original triangle boundary area is the pairing of its two first-corner increments. -/
private theorem triangle_area_increments {count : Nat} (values : Fin count → PrimitivePoint)
    (triangle : OrientedTriangle count) :
    edgeListArea values triangle.boundary =
      edgeArea ((PrimitivePoint.sub (values triangle.second)) (values
        triangle.first))
        ((PrimitivePoint.sub (values triangle.third)) (values triangle.first)) := by
  change edgeArea (values triangle.first) (values triangle.second) +
    (edgeArea (values triangle.second) (values triangle.third) +
      (edgeArea (values triangle.third) (values triangle.first) + 0)) = _
  simp only [edgeArea, PrimitivePoint.sub]
  ring1

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {localValues : Fin faceCount → PrimitiveValues 3} {patch : SewnPatch faces}

/-- Bound the actual retained face-area discrepancy using normalized original corner increments and both inherited
sewing errors. -/
theorem FaceTrace.area_difference_bound (sample : CachedSample patch localValues)
    (trace : FaceTrace localValues sample.sewn.values) {magnitude error :
      Coordinate}
    (nonnegative : 0 ≤ magnitude) (errorNonnegative : 0 ≤ error) (small : error ≤ 1)
    (bounded : ∀ index, Gaussian.Norm.Basic.normSq (localValues trace.source index - localValues trace.source 0) ≤
      magnitude)
    (accurate : Gaussian.Norm.Basic.normSq (trace.errors 1) ≤ error ∧ Gaussian.Norm.Basic.normSq
      (trace.errors 2) ≤ error) :
    Gaussian.Norm.Basic.normSq (edgeListArea sample.energyValues trace.triangle.boundary -
      localTriangleArea (localValues trace.source)) ≤
      32 * (magnitude + 1) * error := by
  rw [triangle_area_increments]
  have conjugate (vertex) : PrimitivePoint.Conjugate
      (sample.energyValues vertex) := by rw [sample.energyValues_eq]; rfl
  have localConjugate (index) : PrimitivePoint.Conjugate
      (energyPrimitivePoint (localValues trace.source index)) := rfl
  have firstBound := PrimitivePoint.bounded_of_conjugate
    (PrimitivePoint.sub_conjugate (localConjugate 1) (localConjugate 0)) (by
      have scalar := bounded 1
      simpa only [Gaussian.Norm.Basic.normSq_eq_canonical, PrimitivePoint.sub,
        energyPrimitivePoint] using scalar)
  have lastBound := PrimitivePoint.bounded_of_conjugate
    (PrimitivePoint.sub_conjugate (localConjugate 2) (localConjugate 0)) (by
      have scalar := bounded 2
      simpa only [Gaussian.Norm.Basic.normSq_eq_canonical, PrimitivePoint.sub,
        energyPrimitivePoint] using scalar)
  apply PrimitivePoint.area_difference_bound
    nonnegative errorNonnegative small firstBound lastBound
  · apply PrimitivePoint.bounded_of_conjugate
      (PrimitivePoint.sub_conjugate
        (PrimitivePoint.sub_conjugate (conjugate _) (conjugate _))
        (PrimitivePoint.sub_conjugate (localConjugate 1) (localConjugate 0)))
    simpa only [Gaussian.Norm.Basic.normSq_eq_canonical, PrimitivePoint.sub, sample.energyValues_eq,
      energyPrimitivePoint, trace.errors_eq,
      show SewnPrimitiveFaces.corner trace.triangle 1 = trace.triangle.second from rfl] using accurate.1
  · apply PrimitivePoint.bounded_of_conjugate
      (PrimitivePoint.sub_conjugate
        (PrimitivePoint.sub_conjugate (conjugate _) (conjugate _))
        (PrimitivePoint.sub_conjugate (localConjugate 2) (localConjugate 0)))
    simpa only [Gaussian.Norm.Basic.normSq_eq_canonical, PrimitivePoint.sub, sample.energyValues_eq,
      energyPrimitivePoint, trace.errors_eq,
      show SewnPrimitiveFaces.corner trace.triangle 2 = trace.triangle.third from rfl] using accurate.2

/-- One retained face trace's squared errors are bounded by the complete original trace-error sum. -/
private theorem trace_errors_le_sum {count : Nat} {values : PrimitiveValues count}
    (entries : List (FaceTrace localValues values)) (trace : FaceTrace localValues
      values) (member : trace ∈ entries) :
    trace.squaredErrors ≤ coordinateSum (entries.map FaceTrace.squaredErrors)
      := by
  have nonnegative (items : List (FaceTrace localValues values)) :
      0 ≤ coordinateSum (items.map FaceTrace.squaredErrors) := by
    induction items with
    | nil => exact le_rfl
    | cons first remaining ih =>
      exact add_nonneg (add_nonneg (Gaussian.Norm.Basic.normSq_nonneg _) (Gaussian.Norm.Basic.normSq_nonneg _)) ih
  induction entries with
  | nil => exact (List.not_mem_nil member).elim
  | cons first remaining ih =>
    rcases Membership.mem_cons.mp member with rfl | member
    · exact le_add_of_nonneg_right (nonnegative remaining)
    · exact (ih member).trans (le_add_of_nonneg_left (add_nonneg (Gaussian.Norm.Basic.normSq_nonneg _)
        (Gaussian.Norm.Basic.normSq_nonneg _)))

/-- Both retained corner errors are bounded by the original face bank's complete squared-error cache. -/
theorem FaceBank.trace_errors_le {indices : List (Fin faceCount)} {boundary : List (OrientedEdge vertexCount)}
    {cut : CutPatch faces indices boundary} {values : PrimitiveValues cut.count}
    (bank : FaceBank cut localValues values) (trace : FaceTrace localValues
      values) (member : trace ∈ bank.entries) :
    Gaussian.Norm.Basic.normSq (trace.errors 1) ≤ bank.squaredErrors ∧ Gaussian.Norm.Basic.normSq
      (trace.errors 2) ≤ bank.squaredErrors := by
  have total := trace_errors_le_sum bank.entries trace member
  rw [← bank.squaredErrors_eq] at total
  exact ⟨(le_add_of_nonneg_right (Gaussian.Norm.Basic.normSq_nonneg _)).trans total,
    (le_add_of_nonneg_left (Gaussian.Norm.Basic.normSq_nonneg _)).trans total⟩

end Purelib.Topology.Surface.Sewing.SewnFaceAreaComparison

namespace Purelib.Integration.Surface.Sewn.Selection.Basic.SewnPrimitiveFaces.CachedSample.FaceSelection

open Purelib.Topology.Surface.Sewing.SewnFaceAreaComparison
open Purelib.Integration.Surface.Sewn.Selection.Basic.SewnPrimitiveFaces.CachedSample
open Purelib.Topology.Polygon.Stokes (OrientedTriangle edgeListArea)
open Purelib.Data.Gaussian.Basic (Canonical)
open _root_.Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Polynomial.Geometry.Grid.CellBoundary (sumValues)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (FaceTrace)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples (CachedSample)

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {localValues : Fin faceCount → PrimitiveValues 3} {patch : SewnPatch faces}

variable {sample : CachedSample patch localValues} {keep : Fin faceCount → Bool}

set_option genInjectivity false in
/-- The local area is computed from exactly the retained source occurrences, not from a projected vertex assignment or a
separately prepared surface. -/
structure LocalArea (selected : FaceSelection sample keep) where
  /-- Cached local area sum over the exact retained original selection. -/ value : Canonical
  /-- The local-area cache reads the source of every retained selected trace. -/ value_eq : value =
    sumValues (fun trace : FaceTrace localValues sample.sewn.values =>
    SewnFaceAreaComparison.localTriangleArea (localValues trace.source)) selected.traces

constructive_injectivity LocalArea

/-- Cache the local triangle-area sum of the exact original selected face traces. -/
def LocalArea.build (selected : FaceSelection sample keep) : selected.LocalArea :=
  ⟨sumValues (fun trace : FaceTrace localValues sample.sewn.values =>
    SewnFaceAreaComparison.localTriangleArea (localValues trace.source)) selected.traces, rfl⟩

/-- The original selected area discrepancy is the full trace-bank sum of selected local differences and zero elsewhere.
-/
theorem LocalArea.difference (selected : FaceSelection sample keep) (area : selected.LocalArea) :
    selected.area - area.value = gaussianSum (sample.faces.entries.map fun trace =>
      if keep trace.source then edgeListArea sample.energyValues trace.triangle.boundary -
        SewnFaceAreaComparison.localTriangleArea (localValues trace.source) else 0) := by
  rw [selected.area_readback, area.value_eq, selected.traces_eq,
    ← CellBoundary.sumValues_sub]
  induction sample.faces.entries with
  | nil => rfl
  | cons first remaining ih =>
    cases equal : keep first.source with
    | false =>
        rw [Filter.filter_cons_of_neg (predicate := fun trace => keep trace.source) (head := first) (tail := remaining)
          (by rw [equal]; exact Bool.noConfusion)]
        simp only [equal, ite_eq_right (show (false : Bool) ≠ true from fun h => Bool.noConfusion h), List.map_cons,
          gaussianSum, -eq_self, -iff_self]
        rw [Gaussian.Basic.zero_add]
        exact ih
    | true =>
        rw [Filter.filter_cons_of_pos (predicate := fun trace => keep trace.source) (head := first) (tail := remaining)
          equal]
        simp only [equal, ite_eq_left (rfl : true = true), sumValues, List.map_cons,
          gaussianSum, -eq_self, -iff_self]
        exact congrArg (_ + ·) ih

end Purelib.Integration.Surface.Sewn.Selection.Basic.SewnPrimitiveFaces.CachedSample.FaceSelection

namespace Purelib.Topology.Surface.Sewing.SewnFaceAreaComparison

open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle PrimitivePoint edgeArea edgeListArea
  triangleWedgeArea)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Basic.Canonical
open _root_.Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum)
open Purelib.Polynomial.Geometry.Grid.CellBoundary (sumValues)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (Coordinate FaceTrace FaceBank)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples (CachedSample)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveRequests (LocalAccuracy Request)
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Integration.Energy.Polygon (energyPrimitivePoint)

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {localValues : Fin faceCount → PrimitiveValues 3} {patch : SewnPatch faces}

variable {indices : List (Fin faceCount)} {boundary : List (OrientedEdge vertexCount)}
  {cut : CutPatch faces indices boundary} {assembly : CutPatch.Assembly faces cut}

set_option genInjectivity false in
/-- A cached sewing request paying the area error for original selected face occurrences.

The local error is capped at one and weighted by magnitude and the complete assembly face count. -/
structure FaceAreaRequest (assembly : CutPatch.Assembly faces cut) (magnitude target : Coordinate)
  where
  /-- The supplied normalized local primitive magnitude bound is nonnegative. -/ nonnegative : 0 ≤ magnitude
  /-- The requested total selected-area error target is strictly positive. -/ positive : 0 < target
  /-- Cached local error allowance used by the original dependent sewing request. -/ error :
    Coordinate
  /-- The local error is capped at one and pays the full weighted original face-count allocation. -/ error_eq : error =
    min 1 (Aggregate.perTerm
    (Weighted.allowance target (32 * (magnitude + 1))) indices.length)
  /-- Retained sewing request for this exact original assembly and cached local error. -/ sewing :
    Request assembly error

constructive_injectivity FaceAreaRequest

namespace FaceAreaRequest

variable {magnitude target : Coordinate}

/-- Cache the weighted original face-area allowance and its dependent sewing request. -/
def build (assembly : CutPatch.Assembly faces cut) (magnitude target : Coordinate)
    (nonnegative : 0 ≤ magnitude) (positive : 0 < target) : FaceAreaRequest assembly magnitude
      target :=
  let error := min 1 (Aggregate.perTerm
    (Weighted.allowance target (32 * (magnitude + 1))) indices.length)
  have weightNonnegative : 0 ≤ 32 * (magnitude + 1) := Fraction.Order.Arithmetic.mul_nonneg_direct
    (by decide +kernel) (add_nonneg nonnegative (by decide))
  have errorPositive : 0 < error := Fraction.Order.Basic.lt_min (by decide) (Aggregate.perTerm_positive
    (Weighted.allowance_positive positive weightNonnegative) _)
  ⟨nonnegative, positive, error, rfl, Request.build assembly error errorPositive⟩

/-- A paid total squared corner error bounds the complete selected face-area discrepancy. -/
theorem accurate_of_totalErrors {patch : SewnPatch faces} (request : FaceAreaRequest patch.assembly
  magnitude target)
    (sample : CachedSample patch localValues) {keep : Fin faceCount → Bool}
    (selected : CachedSample.FaceSelection sample keep)
    (area : selected.LocalArea)
    (bounded : ∀ source index, Gaussian.Norm.Basic.normSq (localValues source index - localValues source 0) ≤
      magnitude)
    (total : sample.faces.squaredErrors < request.error) :
    Gaussian.Norm.Basic.normSq (selected.area - area.value) < target := by
  have small : request.error ≤ 1 := request.error_eq ▸ Fraction.Order.Basic.min_le_left _ _
  have paid : request.error ≤ Aggregate.perTerm
      (Weighted.allowance target (32 * (magnitude + 1))) patch.faceIndices.length :=
    request.error_eq ▸ Fraction.Order.Basic.min_le_right _ _
  have weightNonnegative : 0 ≤ 32 * (magnitude + 1) := Fraction.Order.Arithmetic.mul_nonneg_direct
    (by decide +kernel) (add_nonneg request.nonnegative (by decide))
  have lengthEq : sample.faces.entries.length = patch.faceIndices.length :=
    (Map.length_map FaceTrace.source _).symm.trans (congrArg List.length sample.faces.sources_eq)
  rw [area.difference selected]
  apply Budget.Aggregate.normSq_sum_lt _ request.positive
  intro value member
  obtain ⟨trace, member, equal⟩ := Map.mem_map.mp member
  rw [← equal, Map.length_map, lengthEq]
  split
  · have errors := FaceBank.trace_errors_le sample.faces trace member
    exact (FaceTrace.area_difference_bound
      sample trace request.nonnegative request.sewing.target_positive.le small
      (bounded trace.source) ⟨errors.1.trans total.le, errors.2.trans total.le⟩).trans
      ((Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct paid weightNonnegative).trans
        (WeightedAggregateBudget.weighted_perTerm_le request.positive weightNonnegative _))
  · rw [Gaussian.Norm.Basic.normSq_zero]
    exact (Aggregate.perTerm_positive request.positive _).le

/-- The retained sewing accuracy pays the complete selected original face-area discrepancy. -/
theorem accurate {patch : SewnPatch faces} (request : FaceAreaRequest patch.assembly
  magnitude target)
    (sample : CachedSample patch localValues) {keep : Fin faceCount → Bool}
    (selected : CachedSample.FaceSelection sample keep)
    (area : selected.LocalArea)
    (bounded : ∀ source index, Gaussian.Norm.Basic.normSq (localValues source index - localValues source 0) ≤
      magnitude)
    (locallyAccurate : LocalAccuracy request.sewing.tolerance sample.sewn.readings) :
    Gaussian.Norm.Basic.normSq (selected.area - area.value) < target := by
  have total : sample.faces.squaredErrors < request.error := by
    rw [sample.faces_eq]
    exact request.sewing.accurate sample.sewn.readings locallyAccurate
  exact request.accurate_of_totalErrors sample selected area bounded total

end FaceAreaRequest
end Purelib.Topology.Surface.Sewing.SewnFaceAreaComparison
