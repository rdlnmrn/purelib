module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.Seam
public import Purelib.Topology.Surface.Triangulation.FaceRegion.Partition
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Target intervals of the actual compact projected face regions -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

variable {box : Box} {nextInput : SectionInput box} {equation : Sparse Rational 3}
  {vertices faces : Nat} {original : Stokes.Triangulation vertices faces}
  {originalPoints : Fin vertices → Vector3 Rational}
  {stage : AffineCut.Stage original originalPoints}
  {next : Prepared nextInput equation}
  {images : TargetImages stage next}
  {bank : TargetBank images} {ready : ∀ child, bank.Located child}
  {nextProposal : MeshProposal next.flat.source} {rightMesh : SectionMesh nextProposal}

/-- Assign each original common-stage triangle its actual retained right face index. -/
@[expose] public def assignment (bank : TargetBank images) (child : Fin stage.faceCount) :
    Fin next.flat.faceCount :=
  (bank.get child).1.index

/-- The compact face regions of the actual target assignments keep the common stage's original incidence. -/
public def induceRegions (bank : TargetBank images) : FacePartition.Bank stage.incidence bank.assignment :=
  FacePartition.Bank.build stage.incidence bank.assignment

/-- The inspected crossing has an exact target interval, or both original faces have the same assignment. -/
@[expose] public def PairedOutcome.Resolved {pair : Fin stage.owner.internalEdges.length}
    (outcome : PairedOutcome bank ready rightMesh pair) : Prop :=
  match outcome with
  | .within _ | .across _ (.matched _) => True
  | .across _ (.unresolved _) => False

/-- Decide the original seam check by the retained outcome tag. -/
public instance PairedOutcome.decidableResolved {pair : Fin stage.owner.internalEdges.length}
    (outcome : PairedOutcome bank ready rightMesh pair) : Decidable outcome.Resolved := by
  unfold Resolved
  split <;> infer_instance

/-- Verify every original pair, retaining the original failed pair index for an unresolved crossing. -/
public def PairBank.verify (seams : PairBank bank ready rightMesh) : Check (fun pair => (seams.get pair).Resolved) :=
  Check.check (fun pair => (seams.get pair).Resolved)

set_option genInjectivity false in
/-- An actual compact boundary occurrence with its exact original pair and target interval.

The pair is kept in the source stage's own index space. The selected side
is the orientation of this compact boundary, so the same target interval
can be read from either incident patch without a new search.
-/
public structure BoundaryRead (regions : FacePartition.Bank stage.incidence bank.assignment)
    (label : Fin next.flat.faceCount) (index : Fin (regions.get label).2.triangulation.boundary.length) where
  /-- The original paired edge of the common stage. -/
  pair : Fin stage.owner.internalEdges.length
  /-- The compact boundary selects this original orientation. -/
  reversed : Bool
  /-- The compact boundary index actually reads this original slot. -/
  original : (regions.get label).2.boundarySlot index = .interior pair reversed
  /-- The exact stored target mate and clocks in the original forward pair order. -/
  interval : let first := stage.incidence.corner (.interior pair false)
    let last := stage.incidence.corner (.interior pair true)
    TargetSeam.Interval rightMesh (bank.cornerFace first) (bank.cornerFace last)
      (bank.cornerRow ready first).val.val (bank.cornerRow ready first.next).val.val
      (bank.cornerRow ready last).val.val (bank.cornerRow ready last.next).val.val

/-- Read the actual compact boundary directly from the checked original crossing bank. -/
public def readBoundary (regions : FacePartition.Bank stage.incidence bank.assignment)
    (closed : stage.owner.boundary.length = 0) (seams : PairBank bank ready rightMesh)
    (resolved : ∀ pair, (seams.get pair).Resolved)
    (label : Fin next.flat.faceCount) (index : Fin (regions.get label).2.triangulation.boundary.length) :
    BoundaryRead (ready := ready) (rightMesh := rightMesh) regions label index := by
  match original : (regions.get label).2.boundarySlot index with
  | .boundary absent => exact (Nat.not_lt_zero absent.val (closed ▸ absent.isLt)).elim
  | .interior pair reversed =>
    have exposed := (regions.exposed_pair_iff label pair reversed).mp ⟨index, original⟩
    have different :
        bank.cornerFace (stage.incidence.corner (.interior pair false)) ≠
          bank.cornerFace (stage.incidence.corner (.interior pair true)) := by
      intro same
      cases reversed
      · exact exposed.2 (same.symm.trans exposed.1)
      · exact exposed.2 (same.trans exposed.1)
    match read : seams.get pair with
    | .within same => exact (different same).elim
    | .across _ (.matched interval) => exact ⟨pair, reversed, original, interval⟩
    | .across _ (.unresolved _) =>
      have impossible := resolved pair
      rw [read] at impossible
      exact (show False from impossible).elim

namespace BoundaryRead

variable {regions : FacePartition.Bank stage.incidence bank.assignment}
  {label : Fin next.flat.faceCount} {index : Fin (regions.get label).2.triangulation.boundary.length}

/-- The actual original target edge in the orientation of the compact source boundary. -/
public def targetEdge (read : BoundaryRead (ready := ready) (rightMesh := rightMesh) regions label index) :
    Corner rightMesh.owner :=
  if read.reversed then ⟨bank.cornerFace (stage.incidence.corner (.interior read.pair true)), read.interval.last⟩
  else ⟨bank.cornerFace (stage.incidence.corner (.interior read.pair false)), read.interval.first⟩

/-- The reported target edge belongs to the exact target label of this compact face patch. -/
public theorem targetEdge_face (read : BoundaryRead (ready := ready) (rightMesh := rightMesh) regions label index) :
    read.targetEdge.face = label := by
  have exposed := (regions.exposed_pair_iff label read.pair read.reversed).mp ⟨index, read.original⟩
  have same : read.targetEdge.face = FacePartition.pairLabel stage.incidence bank.assignment
      read.pair read.reversed := by
    unfold targetEdge
    cases read.reversed <;> rfl
  exact same.trans exposed.1

/-- Read the exact closed interval in the orientation of the original target side. -/
public def clocks (read : BoundaryRead (ready := ready) (rightMesh := rightMesh) regions label index) :
    Rational × Rational :=
  let first := stage.incidence.corner (.interior read.pair false)
  let span := TargetSeam.clocks (bank.cornerRow ready first).val.val (bank.cornerRow ready first.next).val.val
    read.interval.first
  if read.reversed then (1 - span.2, 1 - span.1) else span

/-- Both original orientations of the compact boundary give a strict subinterval of the target unit edge. -/
public theorem clocks_inside (read : BoundaryRead (ready := ready) (rightMesh := rightMesh) regions label index) :
    0 ≤ read.clocks.1 ∧ read.clocks.1 < read.clocks.2 ∧ read.clocks.2 ≤ 1 := by
  have fit := read.interval.fits
  unfold clocks
  cases read.reversed
  · exact ⟨fit.2.1, fit.2.2.1, fit.2.2.2.1⟩
  · exact ⟨Arithmetic.sub_nonneg_direct fit.2.2.2.1,
      Arithmetic.sub_lt_sub_left_direct fit.2.2.1 1,
      (Arithmetic.sub_le_sub_left_direct fit.2.1 1).trans_eq (by ring1)⟩

/-- Every weight at the first original source corner reads the directed target edge at the retained first clock. -/
public theorem start_weights (read : BoundaryRead (ready := ready) (rightMesh := rightMesh) regions label index)
    (coordinate : Fin 3) :
    let corner := stage.incidence.corner (.interior read.pair read.reversed)
    (bank.cornerRow ready corner).val.val coordinate =
      edgeWeights read.targetEdge.position read.clocks.1 coordinate := by
  have fit := read.interval.fits
  dsimp only [targetEdge, clocks]
  cases read.reversed
  · exact fit.2.2.2.2.1 coordinate
  · exact fit.2.2.2.2.2.2.1 coordinate

/-- Every weight at the last original source corner reads the directed target edge at the retained last clock. -/
public theorem finish_weights (read : BoundaryRead (ready := ready) (rightMesh := rightMesh) regions label index)
    (coordinate : Fin 3) :
    let corner := stage.incidence.corner (.interior read.pair read.reversed)
    (bank.cornerRow ready corner.next).val.val coordinate =
      edgeWeights read.targetEdge.position read.clocks.2 coordinate := by
  have fit := read.interval.fits
  dsimp only [targetEdge, clocks]
  cases read.reversed
  · exact fit.2.2.2.2.2.1 coordinate
  · exact fit.2.2.2.2.2.2.2 coordinate

end BoundaryRead
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank
