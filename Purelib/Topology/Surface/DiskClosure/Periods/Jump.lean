module

public import Purelib.Topology.Surface.DiskClosure.Periods
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveRefinement
public import Purelib.Topology.Surface.Sewing.SewnPathRequests
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveAccounting
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Basic

/-! # Sewn jump accuracy of each cached native chord model -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveAccounting (Shape shape)
open SewnPrimitiveContacts (ContactBank SourceEdge)
open SewnPrimitivePaths.SewnPrimitiveFaces
open SewnPrimitiveRefinement (ContactRates)
open SewnPrimitiveSamples (CachedSample)

variable {vertices finiteVertices sourceCount capCount diskCount size : Nat}
  {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
  {selected remaining : List (List (OrientedEdge vertices))}
  {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
  {finite : FamilyPreparation surface embed selected remaining capCount triangles}
  {words : Fin diskCount → List (OrientedEdge finiteVertices)}
  {closed : DiskClosure finite.attachment.indexed.triangulation words}
  {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
  {polygon : SewingConnected.SewingForest.SinglePolygon forest}
  {cycles : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
    polygon.patch.cut.anchor}
  {ordinary : Fin size → SourceEdge sourceCount → RefinementProgram}
  {branch : Fin size → (row : Fin capCount) → SourceEdge (triangles row).length → RefinementProgram}
  {disk : Fin size → (row : Fin diskCount) → SourceEdge (closed.1.get row).1.length → RefinementProgram}
  {ordinaryExact : ∀ basis edge stage, ((ordinary basis edge).model stage).aggregateAllowance = 0}
  {branchExact : ∀ basis row edge stage, ((branch basis row edge).model stage).aggregateAllowance = 0}
  {diskExact : ∀ basis row edge stage, ((disk basis row edge).model stage).aggregateAllowance = 0}
  {paths : DependentVector (PeriodChordPath finite closed polygon cycles)}

/-- One exact path amplification for each original chord in the supplied cut.

The coefficient depends on the original cut path and the retained
assembly profile. Every differential basis row reuses the same value.
-/
public abbrev ChartPeriodAmplifications
    (prepared : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
      polygon.patch.cut.anchor) :=
  {values : Vec Rational prepared.1.word.alphabet.count // ∀ chord, values chord =
    (SewnPathRequests.Shape.pathAmplification (shape polygon.patch.assembly)
      (prepared.2.2.1.val.cycles chord).path.cutEdges.length : Rational)}

/-- Cache the shared chord amplification bank using an already retained assembly profile. -/
public def prepareChartPeriodAmplifications
    (prepared : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
      polygon.patch.cut.anchor)
    (profile : Shape) (profileRead : profile = shape polygon.patch.assembly) :
    ChartPeriodAmplifications prepared := by
  let amplification (chord : Fin prepared.1.word.alphabet.count) : Rational :=
    SewnPathRequests.Shape.pathAmplification profile (prepared.2.2.1.val.cycles chord).path.cutEdges.length
  refine ⟨vectorOfFn amplification, fun chord => ?_⟩
  have read := congrArg (fun retained =>
    (SewnPathRequests.Shape.pathAmplification retained (prepared.2.2.1.val.cycles chord).path.cutEdges.length :
      Rational)) profileRead
  exact (vectorOfFn_apply amplification chord).trans read

set_option cleanup.letToHave false in
/-- An original sewn chord jump approximates its already retained chart period model.

The model entry uses the middle traversal of its actual cached based
path. The paid scale comes from the original contact bank and the exact
cut path length. The model equality is used only to transport accuracy.
-/
public theorem ChartPeriodModels.jump_quarter
    (models : ChartPeriodModels finite closed polygon cycles ordinary branch disk
      ordinaryExact branchExact diskExact paths)
    (amplifications : ChartPeriodAmplifications cycles)
    (basis : Fin size) (chord : Fin cycles.1.word.alphabet.count)
    (ordinaryValues : Nat → Fin sourceCount → PrimitiveValues 3)
    (branchValues : Nat → (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    (diskValues : Nat → (row : Fin diskCount) → Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (ordinaryRead : ∀ edge stage, ((ordinary basis edge).model stage).integralSample =
      edge.increment (ordinaryValues stage))
    (branchRead : ∀ row edge stage, ((branch basis row edge).model stage).integralSample =
      edge.increment (branchValues stage row))
    (diskRead : ∀ row edge stage, ((disk basis row edge).model stage).integralSample =
      edge.increment (diskValues stage row))
    {contacts : ContactBank polygon.patch.assembly}
    (rates : ContactRates contacts (fun stage => closed.2.val.cornerValues
      (finite.cornerValues (ordinaryValues stage) (branchValues stage)) (diskValues stage)))
    {localValues : Fin closed.2.val.attachment.triangles.length → PrimitiveValues 3}
    (sample : CachedSample polygon.patch localValues) (stage : Nat)
    (readback : ∀ source, localValues source = closed.2.val.cornerValues
      (finite.cornerValues (ordinaryValues stage) (branchValues stage)) (diskValues stage) source) :
    let cycle := cycles.2.2.1.val.cycles chord
    let scale := 2 * (amplifications.val chord * rates.total)
    normSq ((sample.sewn.values cycle.finish - sample.sewn.values cycle.start) -
      ((models.val basis chord).model stage).integralSample) ≤ quarterRadius scale stage := by
  intro cycle scale
  let path := (paths.get chord).val.2.1
  let discrepancy (program : RefinementProgram) :=
    normSq ((sample.sewn.values cycle.finish - sample.sewn.values cycle.start) - (program.model stage).integralSample)
  have exactJump := path.prepareChartRefinement_jump_quarter finite (ordinary basis) (branch basis) (disk basis)
    (ordinaryExact basis) (branchExact basis) (diskExact basis) ordinaryValues branchValues diskValues
    ordinaryRead branchRead diskRead sample rates stage readback cycle.path.endpoints
  have rateRead := congrArg (fun amplification => quarterRadius (2 * (amplification * rates.total)) stage)
    (amplifications.property chord).symm
  exact (congrArg discrepancy (models.property basis chord)).trans_le (exactJump.trans_eq rateRead)

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
