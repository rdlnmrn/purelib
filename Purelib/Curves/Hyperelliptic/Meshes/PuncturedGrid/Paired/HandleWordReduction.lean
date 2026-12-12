module
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Alternating.Handle.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.HandleCoordinates
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.HandleWords
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodCoordinates
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Boundary.BoundaryCoordinates
import Purelib.Topology.Surface.Sewing.SewingRetraction
import Purelib.Topology.Surface.Sewing.VertexSewing
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.HandleRadicalValues
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.BoundaryWord
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.Forest
import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Surface.Chord.Spanning
import Purelib.Topology.Surface.Cut.BoundaryWord
import Purelib.Topology.Surface.Cut.Patch
import Purelib.Topology.Surface.Sewing.SewingConnected
import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.Topology.Surface.Word.NormalForm
import Purelib.Topology.Surface.Word.PairedWord

open Purelib.Topology.Surface

open Purelib.Algebra

open Purelib.Curves

open Purelib.Data

open Purelib.LinearAlgebra.Alternating

open Purelib.Curves.Hyperelliptic

open Purelib

@[expose] public section

/-! Separate the actual ordered words into handle, physical, and face contributions. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.HandleWords.CutBank.HandleChains

open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian

local notation "vget" => Data.Vector.get

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {bank :
    BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank lifted} {sheet : Fin 2}
  {ordered : BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank.Ordered bank sheet}
    {paired : OrderedBranchPairs.Ordered.Paired ordered} {prepared :
    PeriodPrograms.Prepared paired}

variable {cut : PeriodCoordinates.CutBank prepared} (chains :
  HandleChains cut)

/-- Evaluate only coordinates belonging to the retained handle pivots. -/
def handleValue (weights : HandleCoordinates.CutBank.HandleVector cut) (value
  : Topology.Polygon.Stokes.OrientedEdge lifted.vertices.count → Gaussian.Basic.Canonical) : Gaussian :=
  FiniteSum.Fin.sumFin fun index =>
    @ite Gaussian _ (Handle.Basic.decideHandleIndex cut.normal.pivots index)
      (((vget weights index : Int) : Gaussian.Basic.Canonical) * chains.cycleValues value index) 0

/-- Keep every unused cycle contribution until its physical readback has been applied. -/
def radicalValue (weights : HandleCoordinates.CutBank.HandleVector cut) (value
  : Topology.Polygon.Stokes.OrientedEdge lifted.vertices.count → Gaussian.Basic.Canonical) : Gaussian :=
  FiniteSum.Fin.sumFin fun index =>
    @ite Gaussian _ (Handle.Basic.decideHandleIndex cut.normal.pivots index) 0
      (((vget weights index : Int) : Gaussian.Basic.Canonical) * chains.cycleValues value index)

/-- The original normal-form cycle reading is the sum of its retained handle and radical contributions. -/
theorem value_split (weights : HandleCoordinates.CutBank.HandleVector cut)
  (value : Topology.Polygon.Stokes.OrientedEdge lifted.vertices.count → Gaussian.Basic.Canonical) :
    Boundary.BoundaryCoordinates.WordCoordinates.combine (vget weights) (chains.cycleValues value) =
      chains.handleValue weights value + chains.radicalValue weights value := by
  unfold HandleChains.handleValue
    HandleChains.radicalValue
  rw [← FiniteSum.Fin.sumFin_add]
  apply FiniteSum.Fin.sumFin_congr
  intro index
  refine Decidable.byCases (dec := Handle.Basic.decideHandleIndex cut.normal.pivots index) ?_ ?_
  · intro used
    rw [ite_eq_left used, ite_eq_left used, add_zero]
  · intro unused
    rw [ite_eq_right unused, ite_eq_right unused, zero_add]

/-- This is a physical-boundary sum, not a claimed zero period. -/
theorem radicalValue_physical (weights :
  HandleCoordinates.CutBank.HandleVector cut)
    (value : Topology.Polygon.Stokes.OrientedEdge lifted.vertices.count → Gaussian.Basic.Canonical) (anti : ∀ edge,
      value edge.reverse = -value edge) :
    chains.radicalValue weights value = FiniteSum.Fin.sumFin (fun index =>
      @ite Gaussian _ (Handle.Basic.decideHandleIndex cut.normal.pivots index) 0
        (((vget weights index : Int) : Gaussian.Basic.Canonical) *
          Boundary.BoundaryCoordinates.WordCoordinates.combine (vget (chains.physicalCycleRow index))
          (fun column => value (Sewing.VertexSewing.OrientedEdge.map
            lifted.cutPolygon.patch.cut.vertexLabels (lifted.cutBoundaryWord.alphabet.generators column))))) := by
  apply FiniteSum.Fin.sumFin_congr
  intro index
  refine Decidable.byCases (dec := Handle.Basic.decideHandleIndex cut.normal.pivots index) ?_ ?_
  · intro used
    rw [ite_eq_left used, ite_eq_left used]
  · intro unused
    rw [ite_eq_right unused, ite_eq_right unused, chains.unused_cycleValues index unused value anti]

/-- Combine the old physical remainder with the explicitly retained unused-cycle values. -/
def aPhysicalValue {index : Fin genus} (row :
  HandleCoordinates.CutBank.HandleRow cut index)
    (value : Topology.Polygon.Stokes.OrientedEdge lifted.vertices.count → Gaussian.Basic.Canonical) : Gaussian :=
  chains.radicalValue row.a value +
    Boundary.BoundaryCoordinates.WordCoordinates.combine (chains.chords.rows.get
      index).aPhysical.physical
      (fun column => value (Sewing.VertexSewing.OrientedEdge.map
        lifted.cutPolygon.patch.cut.vertexLabels (lifted.cutBoundaryWord.alphabet.generators column)))

/-- The b-cycle physical reading combines its original radical row with the retained physical boundary correction. -/
def bPhysicalValue {index : Fin genus} (row :
  HandleCoordinates.CutBank.HandleRow cut index)
    (value : Topology.Polygon.Stokes.OrientedEdge lifted.vertices.count → Gaussian.Basic.Canonical) : Gaussian :=
  chains.radicalValue row.b value +
    Boundary.BoundaryCoordinates.WordCoordinates.combine (chains.chords.rows.get
      index).bPhysical.physical
      (fun column => value (Sewing.VertexSewing.OrientedEdge.map
        lifted.cutPolygon.patch.cut.vertexLabels (lifted.cutBoundaryWord.alphabet.generators column)))

/-- The a-cycle word reading equals its handle reading, original physical correction and retained face-boundary
correction. -/
theorem a_word_handle_value {index : Fin genus} (row :
  HandleCoordinates.CutBank.HandleRow cut index)
    (value : Topology.Polygon.Stokes.OrientedEdge lifted.vertices.count → Gaussian.Basic.Canonical) (anti : ∀ edge,
      value edge.reverse = -value edge) :
    Sewing.SewingRetraction.wordValue value (prepared.aWord index) =
      chains.handleValue row.a value + chains.aPhysicalValue row value +
        Sewing.SewingRetraction.faceValue lifted.mesh.triangulation.faces value (cut.rows.get
          index).a.route.correction := by
  rw [chains.a_word_value row value anti, chains.value_split row.a value]
  exact congrArg (· + Sewing.SewingRetraction.faceValue lifted.mesh.triangulation.faces value
    (cut.rows.get index).a.route.correction)
    (add_assoc _ _ _)

/-- The b-cycle word reading equals its handle reading, original physical correction and retained face-boundary
correction. -/
theorem b_word_handle_value {index : Fin genus} (row :
  HandleCoordinates.CutBank.HandleRow cut index)
    (value : Topology.Polygon.Stokes.OrientedEdge lifted.vertices.count → Gaussian.Basic.Canonical) (anti : ∀ edge,
      value edge.reverse = -value edge) :
    Sewing.SewingRetraction.wordValue value (prepared.bWord index) =
      chains.handleValue row.b value + chains.bPhysicalValue row value +
        Sewing.SewingRetraction.faceValue lifted.mesh.triangulation.faces value (cut.rows.get
          index).b.route.correction := by
  rw [chains.b_word_value row value anti, chains.value_split row.b value]
  exact congrArg (· + Sewing.SewingRetraction.faceValue lifted.mesh.triangulation.faces value
    (cut.rows.get index).b.route.correction)
    (add_assoc _ _ _)

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.HandleWords.CutBank.HandleChains
