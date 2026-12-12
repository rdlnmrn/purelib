module

import Purelib.Curves.Hyperelliptic.Basic
import Purelib.LinearAlgebra.Alternating.Handle.Basic
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Cut.BoundaryPairs
import Purelib.Topology.Surface.Cut.Chord
import Purelib.Topology.Surface.Cut.ChordJumps
import Purelib.Topology.Surface.Cut.IntegralPairing
import Purelib.Topology.Surface.Cut.JumpPaths
public import Purelib.Topology.Surface.Sewing.ChordCycleBank
import Purelib.Topology.Surface.Sewing.CutCycleChains
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Surface.Word.NormalForm
import Purelib.Topology.Surface.Word.PairedWord
import Init.Prelude
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.BoundaryWord
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.Forest
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Surface.Cut.BoundaryWord
import Purelib.Topology.Surface.Cut.Patch
import Purelib.Topology.Surface.Sewing.SewingConnected
import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.Topology.Surface.Word.ProjectedEdgePairs
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Curves.Hyperelliptic.Integration.Algebraic.Period
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.LoopMonodromy
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshPathWalks
public import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedGridRootClosure.VertexWalk
public import Purelib.Curves.Hyperelliptic.Periods.PreparedGridPeriodPrograms
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Curves.Hyperelliptic.Paths.OwnerLoopMonodromy
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedGridRootClosure
import Purelib.Roots.SquareRoot.Grid.Walk.Vertex

section

open Purelib.LinearAlgebra.Alternating

open Purelib.Curves.Hyperelliptic

open Purelib.Topology.Polygon

open Purelib.Topology.Surface.Cut

open Purelib.Topology.Surface.Cut.BoundaryPairs.SewingForest

open Purelib.Topology.Surface.Cut.Chord

open Purelib.Topology.Surface.Cut.Chord.CutBoundaryWord
open _root_.Purelib.Topology.Surface.Cut.Chord renaming CutBoundaryWord -> Chord

open Purelib.Topology.Surface.Cut.IntegralPairing

open Purelib.Topology.Surface.Sewing

open Purelib.Topology.Surface.Sewing.ChordCycleBank
open _root_.Purelib.Topology.Surface.Sewing renaming ChordCycleBank -> ChordCycleBank

open Purelib.Topology.Surface.Sewing.VertexSewing

open Purelib.Topology.Surface.Word

open Purelib.Topology.Surface.Word.PairedWord

open Purelib.Topology.Surface.Word.PairedWord.CutBoundaryWord

@[expose] public section

/-!
# Actual mesh chord jumps for computed handle coordinates

Every coordinate used by the normal form is a paired cut generator, so its
occurrence-preserving chord is constructed without a search-success input.
The sampled jump is supported on the original lifted triangle mesh. This
does not yet identify the transformed jump chains with analytic periods.
-/

section

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Topology.Polygon.Stokes
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.QuadraticForm (GaussianMatrix)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes (LiftedPuncturedGrid)
open Purelib.Topology.Surface.Word.NormalForm (WordNormalForm)
open Purelib.Topology.Surface.Sewing.CutCycleChains (ClosedCutCycle)
open Purelib.Topology.Surface.Cut.JumpPaths

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Purelib.Curves.Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}

namespace Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid

/-- Construct the occurrence-preserving paired cut chord for an actual retained normal-form handle index. -/
def handleChord (lifted : Meshes.LiftedPuncturedGrid base)
    (pairing : Purelib.Topology.Surface.Cut.IntegralPairing.CutBoundaryWord lifted.cutBoundaryWord)
    (normal : NormalForm.WordNormalForm (CutBoundaryWord.pairedLetters lifted.cutBoundaryWord)
      (IntegralPairing.wordSignature pairing))
    (index : Fin lifted.cutBoundaryWord.alphabet.count)
    (member : index ∈ Handle.Basic.handleIndices normal.pivots) :
    Topology.Surface.Cut.Chord.CutBoundaryWord lifted.cutBoundaryWord index :=
  Chord.build lifted.cutBoundaryWord index (IntegralPairing.normalForm_paired pairing normal index member)

/-- Fixed paired-cycle geometry is constructed without primitive values. Every later sample and analytic period can
retain this exact bank. -/
def cutChordCycleBank (lifted : Meshes.LiftedPuncturedGrid base) :
    Topology.Surface.Sewing.ChordCycleBank lifted.cutBoundaryWord :=
  ChordCycleBank.build lifted.cutBoundaryWord lifted.cutPolygon.patch.cut.closed

/-- Every component of a transformed handle chain uses only actual lifted triangle edges. Integer weights do not
introduce geometric connectors. -/
theorem cutCycle_supported (lifted : Meshes.LiftedPuncturedGrid base)
    (cycle : CutCycleChains.ClosedCutCycle lifted.cutPolygon.patch.cut.vertexLabels
      (lifted.cutPolygon.patch.cut.boundary.map (OrientedEdge.map lifted.cutPolygon.patch.cut.vertexLabels))) :
    CutPath.Supported (Stokes.triangleEdgeOccurrences lifted.mesh.triangulation.faces) cycle.path.surfaceEdges :=
  CutPath.supported_mono cycle.supported (by
    intro edge member
    exact SinglePolygon.boundary_member lifted.cutPolygon (by
      simpa only [lifted.cutPolygon.patch.cut.boundary_eq] using member))

end Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.ChordJumps

/-- Every edge of the retained sampled cut chord is supported on the original lifted triangle mesh. -/
theorem chord_sample_supported (lifted : Meshes.LiftedPuncturedGrid base)
    {index : Fin lifted.cutBoundaryWord.alphabet.count} {chord : Topology.Surface.Cut.Chord.CutBoundaryWord
      lifted.cutBoundaryWord index}
    {pairing : Purelib.Topology.Surface.Cut.IntegralPairing.CutBoundaryWord lifted.cutBoundaryWord}
    {primitive : Fin lifted.cutPolygon.patch.cut.count → Stokes.PrimitivePoint}
    {values : Fin lifted.cutBoundaryWord.alphabet.count → Stokes.PrimitivePoint}
    (sample : ChordJumps.Sample chord pairing primitive values) :
    CutPath.Supported (Stokes.triangleEdgeOccurrences lifted.mesh.triangulation.faces) sample.path.surfaceEdges :=
  CutPath.supported_mono sample.supported (by
    intro edge member
    exact SinglePolygon.boundary_member lifted.cutPolygon (by
      simpa only [lifted.cutPolygon.patch.cut.boundary_eq] using member))

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.ChordJumps

end

end

section

open Purelib

open Purelib.Curves.Hyperelliptic

open Purelib.Curves.Hyperelliptic.Integration.Algebraic.Period

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.LoopMonodromy

open Purelib.Curves.Hyperelliptic

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover.PreparedClearPathModels

open Purelib.Curves.Hyperelliptic.Periods

open Purelib.Curves.Hyperelliptic.Periods.PreparedGridPeriodPrograms

open Purelib.Topology.Polygon

open Purelib.Topology.Surface.Sewing

open Purelib.Topology.Surface.Sewing.VertexSewing

public section

/-!
# Root-safe period programs for the actual closed cut-mesh chains

Each original cut cycle retains its cut word, projected mesh word, selected
face detours and actual prepared period state. A vector materializes each
component once; integer rows of the normal form can share this bank.
The programs follow these routed cycles, not the old branch-tour basis.
Identifying their integrals with cut-primitive jumps remains separate.
-/

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.CyclePrograms

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Integration.Algebraic.Period.Basis (CertifiedPeriodProgram)
open Purelib.Topology.Polygon.Stokes
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.QuadraticForm (GaussianMatrix)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes (LiftedPuncturedGrid)
open Purelib.Topology.Surface.Sewing.CutCycleChains (ClosedCutCycle)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshPathWalks (RoutedPath)
open Purelib.Topology.Surface.Cut.JumpPaths
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}

/-- An actual closed cut cycle with its retained mesh routing and root-safe period preparation.

The original projected cut word, selected face detours and prepared period walk share an exact walk identity. -/
structure CutCycleProgram (lifted : LiftedPuncturedGrid base) (source : Differential genus)
  where
  /-- The original closed cut cycle with its retained occurrence-preserving surface word. -/ cycle :
    ClosedCutCycle lifted.cutPolygon.patch.cut.vertexLabels
    (lifted.cutPolygon.patch.cut.boundary.map (OrientedEdge.map lifted.cutPolygon.patch.cut.vertexLabels))
  /-- The retained root-safe mesh routing of this exact original cut cycle. -/ routed : RoutedPath
    lifted.mesh cycle.path.surfaceEdges
    (lifted.cutPolygon.patch.cut.vertexLabels cycle.start) (lifted.cutPolygon.patch.cut.vertexLabels cycle.start)
  /-- The actual period walk prepared on the retained routed path and original starting owner. -/ period :
    PeriodWalk base.bank.grid
    (lifted.vertices.coordinate (lifted.cutPolygon.patch.cut.vertexLabels cycle.start))
    (lifted.vertices.owner lifted.frames (lifted.cutPolygon.patch.cut.vertexLabels cycle.start)) source
  /-- The prepared period walk is exactly the retained routed grid walk. -/ walk_eq : period.closed.walk =
    routed.walk.walk

constructive_injectivity CutCycleProgram

namespace CutCycleProgram

variable {lifted : LiftedPuncturedGrid base} {source :
  Differential genus}

/-- The generated-preparation entry point checks the actual routed path's trace and cover. It does not run or compare
against canonical subdivision. -/
@[expose] def ofCovered (cycle : ClosedCutCycle lifted.cutPolygon.patch.cut.vertexLabels
    (lifted.cutPolygon.patch.cut.boundary.map (OrientedEdge.map lifted.cutPolygon.patch.cut.vertexLabels)))
    (routed : RoutedPath lifted.mesh cycle.path.surfaceEdges
      (lifted.cutPolygon.patch.cut.vertexLabels cycle.start) (lifted.cutPolygon.patch.cut.vertexLabels cycle.start))
    (covered : CoveredTracedPath routed.walk.walk.path
      (lifted.vertices.owner lifted.frames (lifted.cutPolygon.patch.cut.vertexLabels cycle.start)))
    (source : Differential genus) :
      CutCycleProgram lifted source :=
  let reference := (BranchCellBank.referenceAt base.bank.toBranchCellBank _
    (lifted.vertices.coordinate_onGrid _)).toLoop
  let closed := routed.walk.rootClosedOfCovered reference covered
  ⟨cycle, routed, PeriodWalk.ofClosed closed source, rfl⟩

/-- Route the original supported cut cycle and retain one root-safe preparation for its actual resulting walk. -/
@[expose] def build (lifted : LiftedPuncturedGrid base)
    (cycle : ClosedCutCycle lifted.cutPolygon.patch.cut.vertexLabels
      (lifted.cutPolygon.patch.cut.boundary.map (OrientedEdge.map lifted.cutPolygon.patch.cut.vertexLabels)))
    (source : Differential genus) :
      CutCycleProgram lifted source :=
  let routed := MeshPathWalks.routePath lifted.mesh cycle.path.surfaceEdges cycle.closed (lifted.cutCycle_supported
    cycle)
  let covered := CoveredTracedPath.build routed.walk.walk.path routed.walk.walk.withinAmbient
    (lifted.vertices.owner lifted.frames (lifted.cutPolygon.patch.cut.vertexLabels cycle.start))
  CutCycleProgram.ofCovered cycle routed covered source

/-- The constructed period preparation retains exactly the supplied original closed cut cycle. -/
theorem build_cycle (lifted : LiftedPuncturedGrid base)
    (cycle : ClosedCutCycle lifted.cutPolygon.patch.cut.vertexLabels
      (lifted.cutPolygon.patch.cut.boundary.map (OrientedEdge.map lifted.cutPolygon.patch.cut.vertexLabels)))
    (source : Differential genus) :
      (CutCycleProgram.build lifted cycle source).cycle =
      cycle := rfl

/-- Read the certified standard-differential period program from the retained original cut-cycle preparation. -/
@[expose] def program (prepared : CutCycleProgram lifted
  source) (differential : Fin genus) :
    CertifiedPeriodProgram curve (PeriodMatrix.standardDifferential differential) prepared.period.cycle :=
  prepared.period.program differential

/-- The original retained cut cycle is supported on the actual lifted triangle mesh. -/
theorem original_supported (prepared : CutCycleProgram
  lifted source) :
    CutPath.Supported (Stokes.triangleEdgeOccurrences lifted.mesh.triangulation.faces) prepared.cycle.path.surfaceEdges
      :=
  lifted.cutCycle_supported prepared.cycle

/-- The retained face-detour realization of the original cycle is supported on the same lifted triangle mesh. -/
theorem routed_supported (prepared : CutCycleProgram lifted
  source) :
    CutPath.Supported (Stokes.triangleEdgeOccurrences lifted.mesh.triangulation.faces) prepared.routed.walk.indexed :=
      by
  rw [prepared.routed.indexed_eq]
  exact prepared.routed.spine.detour_supported

end CutCycleProgram

/-- The bank is independent of integer row weights. All transformed handle chains can reuse its preparations instead of
preparing every row afresh. -/
structure CutCycleProgramBank (lifted : LiftedPuncturedGrid base) (source : Differential
  genus) {count : Nat}
    (cycles : Data.Vector
      (ClosedCutCycle lifted.cutPolygon.patch.cut.vertexLabels
        (lifted.cutPolygon.patch.cut.boundary.map (OrientedEdge.map lifted.cutPolygon.patch.cut.vertexLabels))) count)
          where
  /-- The cached original cycle preparations indexed by the supplied cycle vector. -/ programs :
    Data.Vector (CutCycleProgram lifted source)
    count
  /-- Each cached program retains exactly its original indexed cycle. -/ cycles_eq : ∀ index, (programs index).cycle =
    cycles index

constructive_injectivity CutCycleProgramBank

namespace CutCycleProgramBank

/-- Materialize one original cut-cycle preparation per retained vector entry, preserving exact cycle identity. -/
@[expose] def build (lifted : LiftedPuncturedGrid base) (source : Differential genus) {count
  : Nat}
    (cycles : Data.Vector
      (ClosedCutCycle lifted.cutPolygon.patch.cut.vertexLabels
        (lifted.cutPolygon.patch.cut.boundary.map (OrientedEdge.map lifted.cutPolygon.patch.cut.vertexLabels))) count) :
    CutCycleProgramBank lifted source cycles :=
  ⟨vectorOfFn (fun index => CutCycleProgram.build lifted
    (cycles index) source),
    fun index => by rw [Data.Vector.Basic.vectorOfFn_apply,
      CutCycleProgram.build_cycle]⟩

end CutCycleProgramBank

/-- One fixed topological bank and its actual root-safe component programs. No dummy primitive sample is needed to start
period preparation. -/
structure CutChordPrograms (lifted : LiftedPuncturedGrid base) (source : Differential genus)
  where
  /-- The retained topological chord-cycle bank of the actual original cut boundary word. -/ routes :
    ChordCycleBank lifted.cutBoundaryWord
  /-- The cached component programs for these exact retained chord cycles. -/ programs :
    CutCycleProgramBank lifted source routes.cycles

constructive_injectivity CutChordPrograms

namespace CutChordPrograms

/-- Retain the original cut-boundary chord bank and its shared root-safe component programs. -/
@[expose] def build (lifted : LiftedPuncturedGrid base) (source : Differential genus) :
  CutChordPrograms lifted source :=
  let routes := lifted.cutChordCycleBank
  ⟨routes, CutCycleProgramBank.build lifted source
    routes.cycles⟩

end CutChordPrograms
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.CyclePrograms

end
