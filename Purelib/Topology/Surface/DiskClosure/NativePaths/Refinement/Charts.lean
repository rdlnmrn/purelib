module

public import Purelib.Topology.Surface.DiskClosure.NativePaths.Refinement
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.CapContacts
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Field
import Purelib.Topology.Surface.Sewing.SewnPrimitiveAccounting

/-! # Compose the ordinary, branch and disk programs of one native closed path -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath

open Purelib
open Purelib.Data
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum_map_const)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero)
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveAccounting (shape)
open SewnPrimitiveContacts (ContactBank SourceEdge)
open SewnPrimitivePaths.SewnPrimitiveFaces
open SewnPrimitiveRefinement (ContactRates)
open SewnPrimitiveSamples (CachedSample)
open PrimitiveSewing (PrimitiveValues)

variable {vertices finiteVertices sourceCount capCount diskCount : Nat}
  {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
  {selected remaining : List (List (OrientedEdge vertices))}
  {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
  (finite : FamilyPreparation surface embed selected remaining capCount triangles)
  {words : Fin diskCount → List (OrientedEdge finiteVertices)}
  {closed : DiskClosure finite.attachment.indexed.triangulation words}
  {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
  {polygon : SewingConnected.SewingForest.SinglePolygon forest}
  {edges : List (OrientedEdge polygon.patch.cut.count)}

section Programs

variable
  (ordinary : SourceEdge sourceCount → RefinementProgram)
  (branch : (row : Fin capCount) → SourceEdge (triangles row).length → RefinementProgram)
  (disk : (row : Fin diskCount) → SourceEdge (closed.1.get row).1.length → RefinementProgram)

/-- Select the local program of the original native ordinary, branch or disk occurrence. -/
private def programAt (source : closed.2.val.NativeSource) : RefinementProgram :=
  match source with
  | .inl edge =>
      match (finite.readSource edge).val with
      | .inl original => ordinary original
      | .inr ⟨row, original⟩ => branch row original
  | .inr ⟨row, edge⟩ => disk row edge

variable
  (ordinaryExact : ∀ edge stage, ((ordinary edge).model stage).aggregateAllowance = 0)
  (branchExact : ∀ row edge stage, ((branch row edge).model stage).aggregateAllowance = 0)
  (diskExact : ∀ row edge stage, ((disk row edge).model stage).aggregateAllowance = 0)

include ordinaryExact branchExact diskExact in
/-- Every selected local stage integrates its displayed source cell list exactly. -/
private theorem programAt_exact (source : closed.2.val.NativeSource) (stage : Nat) :
    ((programAt finite ordinary branch disk source).model stage).aggregateAllowance = 0 := by
  cases source with
  | inl edge =>
      change ((match (finite.readSource edge).val with
        | .inl original => ordinary original
        | .inr ⟨row, original⟩ => branch row original).model stage).aggregateAllowance = 0
      cases (finite.readSource edge).val with
      | inl original => exact ordinaryExact original stage
      | inr original => exact branchExact original.1 original.2 stage
  | inr original => exact diskExact original.1 original.2 stage

/-- Concatenate the exact local programs in the order of the retained decoded path.

The finite prefix decodes through its original attachment. Each disk
occurrence already stores its chart row. Both source corners, the ordered
occurrences, and each staged list of polynomial cells are kept.
-/
public def prepareChartRefinement (path : NativePath closed polygon edges) : RefinementProgram :=
  path.prepareRefinement (programAt finite ordinary branch disk)
    (fun source _ stage => programAt_exact finite ordinary branch disk
      ordinaryExact branchExact diskExact source stage)

variable
  (ordinaryValues : Nat → Fin sourceCount → PrimitiveValues 3)
  (branchValues : Nat → (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
  (diskValues : Nat → (row : Fin diskCount) → Fin (closed.1.get row).1.length → PrimitiveValues 3)
  (ordinaryRead : ∀ edge stage, ((ordinary edge).model stage).integralSample = edge.increment (ordinaryValues stage))
  (branchRead : ∀ row edge stage,
    ((branch row edge).model stage).integralSample = edge.increment (branchValues stage row))
  (diskRead : ∀ row edge stage, ((disk row edge).model stage).integralSample = edge.increment (diskValues stage row))

include ordinaryRead branchRead diskRead in
/-- The selected program reads the original source in the same staged closed corner table. -/
private theorem programAt_sample (source : closed.2.val.NativeSource) (stage : Nat) :
    let finiteValues := finite.cornerValues (ordinaryValues stage) (branchValues stage)
    ((programAt finite ordinary branch disk source).model stage).integralSample =
      (closed.2.val.embedSource source).increment (closed.2.val.cornerValues finiteValues (diskValues stage)) := by
  intro finiteValues
  cases source with
  | inl edge =>
      have outer : (closed.2.val.embedSource (.inl edge)).increment
          (closed.2.val.cornerValues finiteValues (diskValues stage)) = edge.increment finiteValues :=
        congrArg (fun values : PrimitiveValues 3 => (values edge.last - values edge.first : Canonical))
          (closed.2.val.cornerValues_ordinary finiteValues (diskValues stage) edge.source)
      refine Eq.trans ?_ outer.symm
      have occurrence := (finite.readSource edge).property
      change ((match (finite.readSource edge).val with
        | .inl original => ordinary original
        | .inr ⟨row, original⟩ => branch row original).model stage).integralSample = edge.increment finiteValues
      generalize (finite.readSource edge).val = original at occurrence ⊢
      have read := congrArg (fun edge => SourceEdge.increment edge finiteValues) occurrence
      cases original with
      | inl original =>
          have inner : (finite.embedSource (.inl original)).increment finiteValues =
              original.increment (ordinaryValues stage) :=
            congrArg (fun values : PrimitiveValues 3 => (values original.last - values original.first : Canonical))
              (finite.cornerValues_ordinary (ordinaryValues stage) (branchValues stage) original.source)
          exact (ordinaryRead original stage).trans (inner.symm.trans read)
      | inr cap =>
          exact (branchRead cap.1 cap.2 stage).trans
            ((finite.cap_source_increment cap.1 (ordinaryValues stage) (branchValues stage) cap.2).symm.trans read)
  | inr original =>
      exact (diskRead original.1 original.2 stage).trans
        (closed.2.val.cap_source_increment original.1 finiteValues (diskValues stage) original.2).symm

include ordinaryRead branchRead diskRead in
/-- The staged chart program reads the exact ordered signed primitive increments.

Each increment uses the original decoded ordinary, branch or disk owner.
The same corner values and stage are used throughout the signed list.
-/
public theorem prepareChartRefinement_sample (path : NativePath closed polygon edges) (stage : Nat) :
    let values := closed.2.val.cornerValues
      (finite.cornerValues (ordinaryValues stage) (branchValues stage)) (diskValues stage)
    ((prepareChartRefinement finite ordinary branch disk ordinaryExact branchExact
      diskExact path).model stage).integralSample =
      gaussianSum (path.2.val.map (fun source => (closed.2.val.embedSource source).increment values)) := by
  intro values
  let select := programAt finite ordinary branch disk
  have read := path.prepareRefinement_sample select (fun source _ stage =>
    programAt_exact finite ordinary branch disk ordinaryExact branchExact diskExact source stage) stage
  exact read.trans (congrArg gaussianSum (Data.List.Map.map_congr_left (fun source _ =>
    programAt_sample finite ordinary branch disk ordinaryValues branchValues diskValues
      ordinaryRead branchRead diskRead source stage)))

include ordinaryRead branchRead diskRead in
/-- The actual sewn jump reads the coherent chart program up to the original contact allowance.

The same family pays the sewn contact bank and supplies all three native
source readings. Exact chart integrals contribute zero extra mismatch;
the original assembly amplification multiplies its cached ordered rate sum.
-/
public theorem prepareChartRefinement_jump_quarter (path : NativePath closed polygon edges)
    {localValues : Fin closed.2.val.attachment.triangles.length → PrimitiveValues 3}
    (sample : CachedSample polygon.patch localValues)
    {contacts : ContactBank polygon.patch.assembly}
    (rates : ContactRates contacts (fun stage => closed.2.val.cornerValues
      (finite.cornerValues (ordinaryValues stage) (branchValues stage)) (diskValues stage)))
    (stage : Nat) (readback : ∀ source, localValues source = closed.2.val.cornerValues
      (finite.cornerValues (ordinaryValues stage) (branchValues stage)) (diskValues stage) source)
    {first last : Fin polygon.patch.cut.count}
    (endpoints : PathEndpoints OrientedEdge.start OrientedEdge.finish edges first last) :
    let sewing := (SewnPathRequests.Shape.pathAmplification (shape polygon.patch.assembly) edges.length :
      Rational) * rates.total
    let program := prepareChartRefinement finite ordinary branch disk ordinaryExact branchExact diskExact path
    normSq ((sample.sewn.values last - sample.sewn.values first) - (program.model stage).integralSample) ≤
      quarterRadius (2 * sewing) stage := by
  intro sewing program
  let selected := programAt finite ordinary branch disk
  have native (source : closed.2.val.NativeSource) :
      ((selected source).model stage).integralSample = (closed.2.val.embedSource source).increment localValues := by
    let edge := closed.2.val.embedSource source
    have reading := programAt_sample finite ordinary branch disk ordinaryValues branchValues diskValues
      ordinaryRead branchRead diskRead source stage
    exact reading.trans (congrArg₂ (fun last first : PrimitiveValues 3 =>
      (last edge.last - first edge.first : Canonical)) (readback edge.source).symm (readback edge.source).symm)
  have nonnegative (source : closed.2.val.NativeSource) (_ : source ∈ path.2.val) :
      normSq ((closed.2.val.embedSource source).increment localValues -
        ((selected source).model stage).integralSample) ≤ quarterRadius 0 stage := by
    rw [native source, Purelib.Data.Gaussian.Basic.sub_self, normSq_zero]
    exact (Rat.Fraction.Field.zero_div_direct _).symm.le
  have actual := path.prepareRefinement_jump_quarter selected
    (fun source _ stage => programAt_exact finite ordinary branch disk ordinaryExact branchExact diskExact source stage)
    sample rates stage readback endpoints (fun _ => 0) nonnegative
  rw [coordinateSum_map_const, Rat.Fraction.Field.mul_zero_direct, Rat.Fraction.Field.mul_zero_direct] at actual
  have allowance : quarterRadius (2 * (sewing + 0)) stage = quarterRadius (2 * sewing) stage :=
    congrArg (fun value => quarterRadius (2 * value) stage)
      ((Rat.Fraction.Field.add_comm sewing 0).trans (Rat.Fraction.Field.zero_add sewing))
  exact actual.trans_eq allowance

end Programs
end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath
