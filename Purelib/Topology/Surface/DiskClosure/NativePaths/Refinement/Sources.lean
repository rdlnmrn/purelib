module

public import Purelib.Topology.Surface.DiskClosure.NativePaths.Refinement.Charts
import Purelib.Data.Gaussian.Norm.Sum.Basic

/-! # The original paid chart families of one native closed path -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath

open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (SourceEdge)

/-- Staged corner values and the exact directed programs of the same original face family.

Each program retains its source face and ordered corner slots. Its stage
has zero cell allowance and reads the signed increment of the supplied
corner table at that stage.
-/
public abbrev ChartSourceFamily (faces : Nat) :=
  (values : Nat → Fin faces → PrimitiveValues 3) ×
  ((edge : SourceEdge faces) → { program : RefinementProgram // ∀ stage,
    (program.model stage).aggregateAllowance = 0 ∧ (program.model stage).integralSample =
      edge.increment (values stage) })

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

/-- Assemble the saved ordinary, branch and disk families on the actual native path.

The attachment decoders keep the original face rows and signed
occurrence order. The program reads the sum of those occurrences in the
same attached corner table at every stage.
-/
public def prepareChartSourceRefinement (ordinary : ChartSourceFamily sourceCount)
    (branch : (row : Fin capCount) → ChartSourceFamily (triangles row).length)
    (disks : (row : Fin diskCount) → ChartSourceFamily (closed.1.get row).1.length)
    (path : NativePath closed polygon edges) :
    { program : RefinementProgram // ∀ stage,
      let values := closed.2.val.cornerValues
        (finite.cornerValues (ordinary.1 stage) (fun row => (branch row).1 stage))
        (fun row => (disks row).1 stage)
      (program.model stage).integralSample =
        gaussianSum (path.2.val.map (fun source => (closed.2.val.embedSource source).increment values)) } :=
  let ordinaryProgram := fun edge => (ordinary.2 edge).val
  let branchProgram := fun row edge => ((branch row).2 edge).val
  let diskProgram := fun row edge => ((disks row).2 edge).val
  let ordinaryExact := fun edge stage => ((ordinary.2 edge).property stage).1
  let branchExact := fun row edge stage => (((branch row).2 edge).property stage).1
  let diskExact := fun row edge stage => (((disks row).2 edge).property stage).1
  ⟨prepareChartRefinement finite ordinaryProgram branchProgram diskProgram ordinaryExact branchExact diskExact path,
    fun stage => prepareChartRefinement_sample finite ordinaryProgram branchProgram diskProgram
      ordinaryExact branchExact diskExact ordinary.1 (fun stage row => (branch row).1 stage)
      (fun stage row => (disks row).1 stage) (fun edge index => ((ordinary.2 edge).property index).2)
      (fun row edge index => (((branch row).2 edge).property index).2)
      (fun row edge index => (((disks row).2 edge).property index).2) path stage⟩

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath
