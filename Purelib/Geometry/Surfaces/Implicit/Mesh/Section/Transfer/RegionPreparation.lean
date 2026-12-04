module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RegionEuler
import Purelib.Data.Fin.Check

/-! # Checked topology and Euler readings of the actual compact projected regions -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

section ClosedStage

variable {box : Box} {nextInput : SectionInput box} {equation : Sparse Rational 3}
  {vertices faces : Nat} {original : Stokes.Triangulation vertices faces}
  {originalPoints : Fin vertices → Vector3 Rational}
  {stage : AffineCut.Stage original originalPoints}
  {next : Prepared nextInput equation}
  {images : TargetImages stage next}
  {bank : TargetBank images} {ready : ∀ child, bank.Located child}
  {nextProposal : MeshProposal next.flat.source} {rightMesh : SectionMesh nextProposal}
  {regions : FacePartition.Bank stage.incidence bank.assignment} {label : Fin next.flat.faceCount}

/-- The compact patch's actual original-slot gluing and the manifold admitted from it. -/
public abbrev PatchManifold (regions : FacePartition.Bank stage.incidence bank.assignment)
    (label : Fin next.flat.faceCount) :=
  (receipt : (regions.get label).2.OccurrenceGluing) ×
    { orders : VectorData (LinkOrder (regions.get label).2.triangulation) (regions.get label).1.vertexCount //
      Manifold receipt.gluing orders }

set_option genInjectivity false in
/-- The actual compact region with checked manifold, winding, and projected triangle outline. -/
public structure ProjectedPatch (regions : FacePartition.Bank stage.incidence bank.assignment)
    (ready : ∀ child, bank.Located child) (rightMesh : SectionMesh nextProposal) (label : Fin next.flat.faceCount) where
  /-- The exact original-slot compact manifold over this region. -/
  topology : PatchManifold regions label
  /-- The same original compact vertex parameters used in the turning checks. -/
  parameters : RegionParameters (regions.get label) ready
  /-- The retained affine turning observations on that actual compact manifold. -/
  winding : RegionParameters.Winding parameters topology.2.2
  /-- The actual compact boundary in the same original target-side clocks. -/
  intervals : BoundaryIntervals regions ready rightMesh label
  /-- The actual successor observations, with the three original triangle corner transitions. -/
  outline : BoundaryIntervals.Outline intervals topology.2.2

/-- A prepared compact region has Euler characteristic one, as derived from its checked exterior. -/
public theorem ProjectedPatch.euler_eq_one (saved : ProjectedPatch regions ready rightMesh label) :
    (regions.get label).2.triangulation.eulerCharacteristic = 1 :=
  saved.outline.euler_eq_one saved.topology.1 saved.winding

set_option genInjectivity false in
/-- The complete compact-region preparation, with original evidence from any stopped stage. -/
public inductive PatchOutcome (regions : FacePartition.Bank stage.incidence bank.assignment)
    (ready : ∀ child, bank.Located child) (rightMesh : SectionMesh nextProposal) (label : Fin next.flat.faceCount) where
  /-- The actual selected region's original-slot topology was not admitted. -/
  | topology (receipt : (regions.get label).2.OccurrenceGluing)
      (orders : VectorData (LinkOrder (regions.get label).2.triangulation) (regions.get label).1.vertexCount)
      (attempt : Manifold.Preparation receipt.gluing orders) (rejected : ¬ attempt.Accepted)
  /-- An original projected corner disagreed with the retained compact vertex parameter. -/
  | parameter (topology : PatchManifold regions label) (parameters : RegionParameters (regions.get label) ready)
      (corner : Corner (regions.get label).2.triangulation) (failed : ¬ parameters.Agrees corner)
  /-- The actual compact affine orientation or a particular original fan was not admitted. -/
  | winding (topology : PatchManifold regions label) (parameters : RegionParameters (regions.get label) ready)
      (attempt : RegionParameters.WindingOutcome parameters topology.2.2)
      (rejected : match attempt with | .prepared _ => False | _ => True)
  /-- The actual compact outline retained a missing or incompatible successor at an original index. -/
  | outline (topology : PatchManifold regions label) (parameters : RegionParameters (regions.get label) ready)
      (winding : RegionParameters.Winding parameters topology.2.2)
      (intervals : BoundaryIntervals regions ready rightMesh label)
      (attempt : BoundaryIntervals.Outcome intervals topology.2.2)
      (rejected : match attempt with | .ready _ => False | _ => True)
  /-- The original compact region has its checked winding and target triangle exterior. -/
  | accepted (saved : ProjectedPatch regions ready rightMesh label)

/-- Prepare the exact projected chart on the already admitted compact manifold. -/
private def inspectWithManifold (topology : PatchManifold regions label)
    (closed : stage.owner.boundary.length = 0)
    (seams : PairBank bank ready rightMesh) (resolved : ∀ pair, (seams.get pair).Resolved) :
    PatchOutcome regions ready rightMesh label :=
  let surface := topology.2.2
  let parameters := RegionParameters.build (regions.get label) ready surface
  match parameters.verify with
  | .conflict corner failed => .parameter topology parameters corner failed
  | .coherent all =>
    match parameters.prepareWinding surface all with
    | .orientation corner failed => .winding topology parameters (.orientation corner failed) True.intro
    | .fan rays readings vertex failed => .winding topology parameters (.fan rays readings vertex failed) True.intro
    | .prepared winding =>
      let intervals := BoundaryIntervals.build regions closed seams resolved label
      match intervals.inspect surface with
      | .missing side noIndex => .outline topology parameters winding intervals (.missing side noIndex) True.intro
      | .nonstraight corners original index failed =>
        .outline topology parameters winding intervals (.nonstraight corners original index failed) True.intro
      | .ready outline => .accepted ⟨topology, parameters, winding, intervals, outline⟩

/-- Check one actual compact region from its original paired seam results. -/
public def inspectClosedPatch (regions : FacePartition.Bank stage.incidence bank.assignment)
    (closed : stage.owner.boundary.length = 0)
    (seams : PairBank bank ready rightMesh) (resolved : ∀ pair, (seams.get pair).Resolved)
    (label : Fin next.flat.faceCount) : PatchOutcome regions ready rightMesh label :=
  let receipt := (regions.get label).2.occurrenceGluing
  let observed := receipt.prepare
  match observed.2 with
  | .incidence attempt rejected => .topology receipt observed.1 (.incidence attempt rejected) id
  | .link incidence vertex attempt rejected => .topology receipt observed.1 (.link incidence vertex attempt rejected) id
  | .surface surface => inspectWithManifold ⟨receipt, observed.1, surface⟩ closed seams resolved

/-- All actual compact attempts, indexed by the exact original target face. -/
public abbrev PatchBank (regions : FacePartition.Bank stage.incidence bank.assignment)
    (ready : ∀ child, bank.Located child) (rightMesh : SectionMesh nextProposal) :=
  DependentVector (PatchOutcome regions ready rightMesh)

/-- Build and retain one compact attempt for every original target face. -/
public def inspectClosedPatches (regions : FacePartition.Bank stage.incidence bank.assignment)
    (closed : stage.owner.boundary.length = 0)
    (seams : PairBank bank ready rightMesh) (resolved : ∀ pair, (seams.get pair).Resolved) :
    PatchBank regions ready rightMesh :=
  DependentVector.ofFn (inspectClosedPatch regions closed seams resolved)

namespace PatchBank

/-- The actual original target face has a successful compact winding and outline. -/
@[expose] public def Admitted (attempt : PatchBank regions ready rightMesh) (label : Fin next.flat.faceCount) : Prop :=
  match attempt.get label with
  | .accepted _ => True
  | _ => False

/-- Decide successful compact preparation using the retained original outcome. -/
public instance (attempt : PatchBank regions ready rightMesh) (label : Fin next.flat.faceCount) :
    Decidable (attempt.Admitted label) := by
  unfold Admitted
  split <;> infer_instance

/-- Identify an original target face with a stopped compact attempt, or verify all actual compact regions. -/
public def verify (attempt : PatchBank regions ready rightMesh) : Check attempt.Admitted :=
  Check.check attempt.Admitted

/-- Read the same original compact certificate from its retained successful patch outcome. -/
public def read (attempt : PatchBank regions ready rightMesh) (label : Fin next.flat.faceCount)
    (admitted : attempt.Admitted label) : ProjectedPatch regions ready rightMesh label := by
  unfold Admitted at admitted
  match actual : attempt.get label with
  | .accepted saved => exact saved
  | .topology .. | .parameter .. | .winding .. | .outline .. =>
    rw [actual] at admitted
    exact False.elim admitted

end PatchBank

end ClosedStage

variable {box : Box} {input nextInput : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {mesh : SectionMesh proposal}
  {stage : AffineCut.Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal)}
  {next : Prepared nextInput equation}
  {images : TargetImages stage next}
  {bank : TargetBank images} {ready : ∀ child, bank.Located child}
  {nextProposal : MeshProposal next.flat.source} {rightMesh : SectionMesh nextProposal}

/-- Check one actual compact region of an original implicit mesh refinement. -/
public def inspectPatch (regions : FacePartition.Bank stage.incidence bank.assignment)
    (seams : PairBank bank ready rightMesh) (resolved : ∀ pair, (seams.get pair).Resolved)
    (label : Fin next.flat.faceCount) : PatchOutcome regions ready rightMesh label :=
  inspectClosedPatch regions (stage.boundary_eq.trans mesh.closed) seams resolved label

/-- Check every actual compact region of an original implicit mesh refinement. -/
public def inspectPatches (regions : FacePartition.Bank stage.incidence bank.assignment)
    (seams : PairBank bank ready rightMesh) (resolved : ∀ pair, (seams.get pair).Resolved) :
    PatchBank regions ready rightMesh :=
  inspectClosedPatches regions (stage.boundary_eq.trans mesh.closed) seams resolved

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank
