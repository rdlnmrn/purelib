module

public import Purelib.Topology.Surface.DiskClosure.Periods.Sources
public import Purelib.Topology.Surface.DiskClosure.Periods.Jump
public import Purelib.Topology.Surface.Sewing.SewnEnergyBoundary.PeriodMatrix.Requests
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Basic

/-! # The costed comparison of retained chart names with the original sewn basis -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open NativePath (ChartSourceFamily)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing
open SewnEnergyBoundary (namedMatrixComparisonScale prepareNamedMatrixComparison)
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveSamples (CachedSample)
open SewnPrimitiveContacts (ContactBank)
open SewnPrimitiveRefinement (ContactRates)

variable {vertices finiteVertices sourceCount capCount diskCount size : Nat}
  {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
  {selected remaining : List (List (OrientedEdge vertices))}
  {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
  {finite : FamilyPreparation surface embed selected remaining capCount triangles}
  {words : Fin diskCount → List (OrientedEdge finiteVertices)}
  {closed : DiskClosure finite.attachment.indexed.triangulation words}
  {ordinary : Fin size → ChartSourceFamily sourceCount}
  {branch : Fin size → (row : Fin capCount) → ChartSourceFamily (triangles row).length}
  {disks : Fin size → (row : Fin diskCount) → ChartSourceFamily (closed.1.get row).1.length}
  {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
  {polygon : SewingConnected.SewingForest.SinglePolygon forest}
  {cycles : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
    polygon.patch.cut.anchor}
  {dimension : cycles.2.1.2.pivots.length = size}
  (amplifications : ChartPeriodAmplifications cycles)
  {contacts : ContactBank polygon.patch.assembly}
  (rates : ∀ basis, ContactRates contacts (fun stage => chartBasisCornerValues finite closed ordinary branch disks
    stage basis))

/-- Charge the retained contact total of one basis by the original cached chord amplification. -/
public abbrev chartBasisJumpScales (basis : Fin size) (chord : Fin cycles.1.word.alphabet.count) : Rational :=
  2 * (amplifications.val chord * (rates basis).total)

namespace ChartSourceNamedPeriods

variable (named : ChartSourceNamedPeriods finite closed ordinary branch disks polygon cycles dimension)

/-- Pay one entrywise request for the original A/B names and the saved chord models. -/
public def prepareComparison (floor : Nat) (requested : Rational) (positive : 0 < requested) :
    Search.Selection (namedMatrixComparisonScale cycles named.weights.val named.models.val
      (chartBasisJumpScales amplifications rates)) floor requested :=
  prepareNamedMatrixComparison cycles named.weights.val named.models.val
    (chartBasisJumpScales amplifications rates) floor requested positive

/-- The original sewn jump and cached chart model discrepancy at the same observation. -/
public abbrev ChordJumpBound (stage : Nat)
    {localValues : Fin closed.2.val.attachment.triangles.length → PrimitiveValues 3}
    (sample : CachedSample polygon.patch localValues)
    (basis : Fin size) (chord : Fin cycles.1.word.alphabet.count) : Prop :=
  let path := cycles.2.2.1.val.cycles chord
  normSq ((sample.sewn.values path.finish - sample.sewn.values path.start) -
    ((named.models.val basis chord).model stage).integralSample) ≤
      quarterRadius (chartBasisJumpScales amplifications rates basis chord) stage

/-- The retained source model approximates its original sewn endpoints. -/
public theorem chord_jump_quarter (stage : Nat)
    {localValues : Fin closed.2.val.attachment.triangles.length → PrimitiveValues 3}
    (sample : CachedSample polygon.patch localValues)
    (basis : Fin size) (chord : Fin cycles.1.word.alphabet.count)
    (readback : ∀ source, localValues source =
      chartBasisCornerValues finite closed ordinary branch disks stage basis source) :
    ChordJumpBound amplifications rates named stage sample basis chord :=
    ChartPeriodModels.jump_quarter (finite := finite) (closed := closed) (polygon := polygon)
      (cycles := cycles) (paths := named.paths)
      (ordinary := fun row edge => ((ordinary row).2 edge).val)
      (branch := fun row cap edge => ((branch row cap).2 edge).val)
      (disk := fun row disk edge => ((disks row disk).2 edge).val)
      (ordinaryExact := fun row edge index => (((ordinary row).2 edge).property index).1)
      (branchExact := fun row cap edge index => (((branch row cap).2 edge).property index).1)
      (diskExact := fun row disk edge index => (((disks row disk).2 edge).property index).1)
      (contacts := contacts) named.models amplifications basis chord
      (ordinary basis).1 (fun stage row => (branch basis row).1 stage) (fun stage row => (disks basis row).1 stage)
      (fun edge stage => (((ordinary basis).2 edge).property stage).2)
      (fun row edge stage => (((branch basis row).2 edge).property stage).2)
      (fun row edge stage => (((disks basis row).2 edge).property stage).2)
      (rates basis) sample stage readback

end ChartSourceNamedPeriods
end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
