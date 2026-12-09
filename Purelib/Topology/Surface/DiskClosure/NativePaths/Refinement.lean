module

public import Purelib.Topology.Surface.DiskClosure.NativePaths
public import Purelib.Integration.Program.Gaussian.Concatenation.Exact
public import Purelib.Topology.Surface.Sewing.SewnPathRequests
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Data.List.Map
import Purelib.Data.List.Flatten
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Topology.Surface.Sewing.SewnPrimitiveAccounting
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts

/-! # Coherent path models from the original ordered native source occurrences -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath

open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_add_scales quarterRadius_mul)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Data.Gaussian.Norm.Sum.Bounds (normSq_gaussianSum_map_sub_quarter_le_sum)
open Purelib.Data.List.Map (map_map mem_map)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (add_le_add_direct mul_le_mul_of_nonneg_left_direct)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes (OrientedEdge Triangulation)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveAccounting (shape)
open SewnPrimitiveContacts (ContactBank SourceEdge)
open SewnPrimitivePaths.SewnPrimitiveFaces
open SewnPrimitiveRefinement (ContactRates)
open SewnPrimitiveSamples (CachedSample)
open PrimitiveSewing (PrimitiveValues)

variable {original faceCount count : Nat} {surface : Triangulation original faceCount}
  {words : Fin count → List (OrientedEdge original)} {closed : DiskClosure surface words}
  {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
  {polygon : SewingConnected.SewingForest.SinglePolygon forest} {edges : List (OrientedEdge polygon.patch.cut.count)}

/-- Materialize the complete original native source path program after choosing each occurrence's chart program.

The finite or disk labels come from the stored signed word. Mapping the
source programs once preserves its exact order and all repeated
occurrences. Later stages read those programs' original cell models.
-/
public def prepareRefinement (path : NativePath closed polygon edges)
    (program : closed.2.val.NativeSource → RefinementProgram)
    (exactModels : ∀ source ∈ path.2.val, ∀ stage, ((program source).model stage).aggregateAllowance = 0) :
    RefinementProgram :=
  RefinementProgram.concatenateExact (path.2.val.map program) (by
    intro block membership stage
    rcases mem_map.mp membership with ⟨source, included, rfl⟩
    exact exactModels source included stage)

/-- The path refinement retains the exact ordered original stage cells at every native source. -/
public theorem prepareRefinement_cells (path : NativePath closed polygon edges)
    (program : closed.2.val.NativeSource → RefinementProgram)
    (exactModels : ∀ source ∈ path.2.val, ∀ stage, ((program source).model stage).aggregateAllowance = 0)
    (stage : Nat) :
    ((path.prepareRefinement program exactModels).model stage).cells =
      path.2.val.flatMap (fun source => ((program source).model stage).cells) := by
  unfold prepareRefinement
  rw [RefinementProgram.concatenateExact_cells, Purelib.Data.List.Flatten.flatMap_map]

/-- Its original stage sample reads the same native signed occurrence list as its models. -/
public theorem prepareRefinement_sample (path : NativePath closed polygon edges)
    (program : closed.2.val.NativeSource → RefinementProgram)
    (exactModels : ∀ source ∈ path.2.val, ∀ stage, ((program source).model stage).aggregateAllowance = 0)
    (stage : Nat) :
    ((path.prepareRefinement program exactModels).model stage).integralSample =
      gaussianSum (path.2.val.map (fun source => ((program source).model stage).integralSample)) := by
  unfold prepareRefinement
  rw [RefinementProgram.concatenateExact_sample, map_map]
  rfl

/-- Bound the actual sewn jump by the coherent refinement of this original native path.

The staged corner family supplies the original assembly's contact rates.
Each chart program pays its own real native source occurrence at the
same stage. The derived total scale keeps the original path amplification
and the original ordered native occurrence count.
-/
public theorem prepareRefinement_jump_quarter (path : NativePath closed polygon edges)
    (program : closed.2.val.NativeSource → RefinementProgram)
    (exactModels : ∀ source ∈ path.2.val, ∀ stage, ((program source).model stage).aggregateAllowance = 0)
    {localValues : Fin closed.2.val.attachment.triangles.length → PrimitiveValues 3}
    (sample : CachedSample polygon.patch localValues)
    {family : Nat → Fin closed.2.val.attachment.triangles.length → PrimitiveValues 3}
    {contacts : ContactBank polygon.patch.assembly} (rates : ContactRates contacts family) (stage : Nat)
    (readback : ∀ source, localValues source = family stage source)
    {first last : Fin polygon.patch.cut.count}
    (endpoints : PathEndpoints OrientedEdge.start OrientedEdge.finish edges first last)
    (scales : closed.2.val.NativeSource → Rational)
    (paid : ∀ source ∈ path.2.val,
      normSq ((closed.2.val.embedSource source).increment localValues -
        ((program source).model stage).integralSample) ≤ quarterRadius (scales source) stage) :
    let sewing := (SewnPathRequests.Shape.pathAmplification (shape polygon.patch.assembly) edges.length :
      Rational) * rates.total
    let blocks := (path.2.val.length : Rational) * coordinateSum (path.2.val.map scales)
    normSq ((sample.sewn.values last - sample.sewn.values first) -
      ((path.prepareRefinement program exactModels).model stage).integralSample) ≤
      quarterRadius (2 * (sewing + blocks)) stage := by
  intro sewing blocks
  let reading := CachedSample.pathSample sample path.1
  have sewingPaid : reading.bound ≤ quarterRadius sewing stage :=
    SewnPathRequests.PathSources.cached_bound_le_of_rates sample rates stage readback path.1
  have sourceRead : reading.value = gaussianSum
      (path.2.val.map (fun source => (closed.2.val.embedSource source).increment localValues)) := by
    let increment := fun source : SourceEdge closed.2.val.attachment.triangles.length =>
      source.increment localValues
    have read := congrArg (fun sources : List (SourceEdge closed.2.val.attachment.triangles.length) =>
      gaussianSum (sources.map increment)) path.2.property.1.symm
    exact reading.value_eq_sources.trans (read.trans (congrArg gaussianSum
      (map_map increment closed.2.val.embedSource path.2.val)))
  have compared : normSq (reading.value - ((path.prepareRefinement program exactModels).model stage).integralSample) ≤
      quarterRadius blocks stage := by
    rw [sourceRead, path.prepareRefinement_sample]
    exact normSq_gaussianSum_map_sub_quarter_le_sum path.2.val
      (fun source => (closed.2.val.embedSource source).increment localValues)
      (fun source => ((program source).model stage).integralSample) scales stage paid
  exact ((reading.compare_bound endpoints compared).trans (mul_le_mul_of_nonneg_left_direct
    (add_le_add_direct sewingPaid le_rfl) (by decide : (0 : Rational) ≤ 2))).trans_eq (by
      rw [quarterRadius_add_scales, mul_comm (2 : Rational), quarterRadius_mul]
      exact congrArg (fun scale => quarterRadius scale stage) (mul_comm _ _))

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath
