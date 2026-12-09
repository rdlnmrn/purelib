module

public import Purelib.Topology.Surface.DiskClosure.NativePaths.BasedChord
public import Purelib.Topology.Surface.DiskClosure.NativePaths.Refinement.Charts
public import Purelib.Topology.Surface.Cut.ClosedCycles.Periods
import Purelib.Data.Vector.Basic

/-! # Named periods of the original based native chord bank -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Riemann.Periods.PeriodMatrix (NamedMatrix)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge)

variable {vertices finiteVertices sourceCount capCount diskCount : Nat}
  {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
  {selected remaining : List (List (OrientedEdge vertices))}
  {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
  (finite : FamilyPreparation surface embed selected remaining capCount triangles)
  {words : Fin diskCount → List (OrientedEdge finiteVertices)}
  (closed : DiskClosure finite.attachment.indexed.triangulation words)
  {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
  (polygon : SewingConnected.SewingForest.SinglePolygon forest)
  (cycles : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
    polygon.patch.cut.anchor)

/-- The full signed path at one original chord index, with its exact based-source identity.

The checked path includes both traversals of the saved stem and the
original middle chord. Its native list keeps the face owners, ordered
corners and repeated occurrences in their original order.
-/
public abbrev PeriodChordPath (index : Fin cycles.1.word.alphabet.count) :=
  let bank := cycles.2.2.1
  { path : NativeBasedChord closed polygon bank.val index //
    path = prepareNativeBasedChord closed polygon bank.val bank.property index }

/-- Cache all actual based paths once, in the original cut alphabet order. -/
public def preparePeriodChordPaths :
    DependentVector (PeriodChordPath finite closed polygon cycles) :=
  DependentVector.ofFn fun index =>
    let bank := cycles.2.2.1
    ⟨prepareNativeBasedChord closed polygon bank.val bank.property index, rfl⟩

section Models

variable {size : Nat}
  (ordinary : Fin size → SourceEdge sourceCount → RefinementProgram)
  (branch : Fin size → (row : Fin capCount) → SourceEdge (triangles row).length → RefinementProgram)
  (disk : Fin size → (row : Fin diskCount) → SourceEdge (closed.1.get row).1.length → RefinementProgram)
  (ordinaryExact : ∀ basis edge stage, ((ordinary basis edge).model stage).aggregateAllowance = 0)
  (branchExact : ∀ basis row edge stage, ((branch basis row edge).model stage).aggregateAllowance = 0)
  (diskExact : ∀ basis row edge stage, ((disk basis row edge).model stage).aggregateAllowance = 0)

/-- A stored program for each basis and chord position, over the actual cached path.

The entry equality identifies the same chart program used for construction.
-/
public abbrev ChartPeriodModels (paths : DependentVector (PeriodChordPath finite closed polygon cycles)) :=
  { models : Vec (Vec RefinementProgram cycles.1.word.alphabet.count) size //
    ∀ basis chord, models basis chord =
      NativePath.prepareChartRefinement finite (ordinary basis) (branch basis) (disk basis)
        (ordinaryExact basis) (branchExact basis) (diskExact basis) (paths.get chord).val.2.1 }

/-- Assemble the original chart programs for each basis index and cached native chord.

The exact ordinary, branch and disk models are concatenated on the stored
middle chord, keeping the original cut endpoints used for its sewn
payment. The two ordered stems remain in the same cached based path.
-/
public def prepareChartPeriodModels
    (paths : DependentVector (PeriodChordPath finite closed polygon cycles)) :
    ChartPeriodModels finite closed polygon cycles ordinary branch disk ordinaryExact branchExact diskExact paths := by
  let entry (basis : Fin size) (chord : Fin cycles.1.word.alphabet.count) : RefinementProgram :=
    NativePath.prepareChartRefinement finite (ordinary basis) (branch basis) (disk basis)
      (ordinaryExact basis) (branchExact basis) (diskExact basis) (paths.get chord).val.2.1
  let row (basis : Fin size) := vectorOfFn (entry basis)
  refine ⟨vectorOfFn row, fun basis chord => ?_⟩
  have read := congrArg (fun values : Vec RefinementProgram cycles.1.word.alphabet.count => values chord)
    (vectorOfFn_apply row basis)
  exact read.trans (vectorOfFn_apply (entry basis) chord)

set_option genInjectivity false in
/-- Signed cycle period weights and named A/B period matrices built from a given model matrix. -/
public structure PeriodMatrices {source target size : Nat}
    {labels : Fin source → Fin target} {edges : List (OrientedEdge source)} {anchor : Fin source}
    (cycles : ClosedCutWord.CyclePreparation labels edges anchor)
    (dimension : cycles.2.1.2.pivots.length = size)
    (models : Vec (Vec RefinementProgram cycles.1.word.alphabet.count) size) where
  /-- Saved signed cycle period weights paired with their preparation identity. -/
  weights : { weights : DependentVector cycles.PeriodCoefficients //
    weights = cycles.preparePeriodCoefficients }
  /-- Named A and B period matrices paired with their defining identity. -/
  names : { names : NamedMatrix size × NamedMatrix size //
    names = cycles.namedMatrices dimension weights.val models }

/-- The original signed A/B names and the exact paths, model entries and weights used to build them. -/
@[expose] public def ChartNamedPeriods (dimension : cycles.2.1.2.pivots.length = size) :=
  (paths : DependentVector (PeriodChordPath finite closed polygon cycles)) ×
  (models : ChartPeriodModels finite closed polygon cycles ordinary branch disk ordinaryExact branchExact diskExact
    paths) ×
  PeriodMatrices cycles dimension models.val

namespace ChartNamedPeriods

/-- Read the cached based native chord paths. -/
@[expose] public def paths {dimension : cycles.2.1.2.pivots.length = size}
    (named : ChartNamedPeriods finite closed polygon cycles ordinary branch disk ordinaryExact branchExact diskExact
      dimension) : DependentVector (PeriodChordPath finite closed polygon cycles) :=
  named.1

/-- Read the retained chart refinement models built over the cached chord paths. -/
@[expose] public def models {dimension : cycles.2.1.2.pivots.length = size}
    (named : ChartNamedPeriods finite closed polygon cycles ordinary branch disk ordinaryExact branchExact diskExact
      dimension) : ChartPeriodModels finite closed polygon cycles ordinary branch disk ordinaryExact branchExact
      diskExact named.paths :=
  named.2.1

/-- Read the saved signed cycle period weights paired with their preparation identity. -/
@[expose] public def weights {dimension : cycles.2.1.2.pivots.length = size}
    (named : ChartNamedPeriods finite closed polygon cycles ordinary branch disk ordinaryExact branchExact diskExact
      dimension) : { weights : DependentVector cycles.PeriodCoefficients //
      weights = cycles.preparePeriodCoefficients } :=
  named.2.2.weights

/-- Read the named A and B period matrices paired with their defining identity. -/
@[expose] public def names {dimension : cycles.2.1.2.pivots.length = size}
    (named : ChartNamedPeriods finite closed polygon cycles ordinary branch disk ordinaryExact branchExact diskExact
      dimension) : { names : NamedMatrix size × NamedMatrix size //
      names = cycles.namedMatrices dimension named.weights.val named.models.val } :=
  named.2.2.names

end ChartNamedPeriods

set_option cleanup.letToHave false in
/-- Build both named period matrices with the original pivot rows and chart models.

The supplied equality identifies the saved pivot count with the existing
basis dimension. The returned paths and exact chart models are the values
consumed by the original named-matrix constructor.
-/
public def prepareChartNamedPeriods (dimension : cycles.2.1.2.pivots.length = size) :
    ChartNamedPeriods finite closed polygon cycles ordinary branch disk ordinaryExact branchExact diskExact
      dimension :=
  let paths := preparePeriodChordPaths finite closed polygon cycles
  let models := prepareChartPeriodModels finite closed polygon cycles ordinary branch disk ordinaryExact branchExact
    diskExact paths
  let weights := cycles.preparePeriodCoefficients
  ⟨paths, models, ⟨⟨weights, rfl⟩, ⟨cycles.namedMatrices dimension weights models.val, rfl⟩⟩⟩

end Models

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
