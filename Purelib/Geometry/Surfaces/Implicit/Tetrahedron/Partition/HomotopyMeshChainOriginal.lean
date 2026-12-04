module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.HomotopyMeshChainEndpoint
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.HomotopyMeshEndpointAuto

/-! # Automatic topology comparison of two original implicit preparations -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Polynomial.Multivariate (Sparse)
open SectionVolume.Homotopy
open SectionVolume.Homotopy.Samples.AtTime (MeshCheck RetainedMesh)

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation}
  {firstProposal : MeshProposal first.flat.source} {lastProposal : MeshProposal last.flat.source}
  (firstMesh : SectionMesh firstProposal) (lastMesh : SectionMesh lastProposal)

section Endpoint

variable {initial terminal : box.Partition}
  {source : SectionVolume equation initial} {target : SectionVolume equation terminal}
  {shared : CommonRefinement initial terminal} {saved : Samples source target shared}
  {time : Rational} {sample : Samples.AtTime saved time} {proper : box.Proper}
  (attempt : MeshCheck sample proper) (original : Prepared firstInput equation)
  {proposal : MeshProposal original.flat.source} (mesh : SectionMesh proposal)

set_option genInjectivity false in
/-- An original sampled endpoint failed to assemble, or retained its attempted original attachment. -/
public inductive EndpointCheck (planeBudget : Nat) where
  /-- The actual common endpoint has no ready original closed mesh. -/
  | stopped (failure : attempt.retain = none)
  /-- The same actual ready endpoint feeds its exact or planar original-mesh attachment. -/
  | checked (ready : RetainedMesh attempt) (attachment : ready.Attachment original mesh planeBudget)
      (computed : attachment = ready.attachOriginal original mesh planeBudget)

/-- Attach the retained ready common endpoint to its original prepared mesh within the plane budget. -/
public def checkEndpoint (planeBudget : Nat) : EndpointCheck attempt original mesh planeBudget := by
  match ready : attempt.retain with
  | none => exact .stopped ready
  | some retained =>
    exact .checked retained (retained.attachOriginal original mesh planeBudget) rfl

end Endpoint

set_option genInjectivity false in
/-- Compare two original closed triangulations by preparing their common homotopy.

The attempt retains both original oriented meshes, the actual common
samples and complete ordered phase bank, and both independently tried
attachments of the original meshes to their common sampled endpoints.
Each finite excess or geometry failure remains accessible with its
exact original owners and evidence.
-/
public structure HomotopyComparison (planeBudget : Nat) where
  /-- The cached common ambient subdivision of the two actual original partitions. -/
  refinement : CommonRefinement firstInput.partition lastInput.partition
  /-- The cached subdivision is the original common refinement. -/
  refinement_eq : refinement = firstInput.partition.common lastInput.partition
  /-- The actual common ambient sample bank of the two original prepared sections. -/
  samples : Samples first.sections last.sections refinement
  /-- The common samples were evaluated from the retained original interpolants. -/
  samples_eq : samples = Samples.build first.sections last.sections refinement first.proper
  /-- The actual original unit time zero section assembly. -/
  initial : MeshCheck (samples.atTime 0) first.proper
  /-- The initial assembly used the original common ambient values. -/
  initial_eq : initial = (samples.atTime 0).checkMesh first.proper
  /-- The actual original unit time one section assembly. -/
  terminal : MeshCheck (samples.atTime 1) first.proper
  /-- The terminal assembly used the original common ambient values. -/
  terminal_eq : terminal = (samples.atTime 1).checkMesh first.proper
  /-- The retained midpoint phase attempts at every original clock interval. -/
  phases : Samples.PhaseMeshes samples first.proper
  /-- All midpoint attempts were computed from the same original sample bank. -/
  phases_eq : phases = Samples.PhaseMeshes.build samples first.proper
  /-- The original event comparisons computed on those retained midpoint attempts. -/
  chain : phases.Chain
  /-- The retained comparisons checked the actual original phase chain. -/
  chain_eq : chain = Samples.PhaseMeshes.Chain.build phases
  /-- The resulting original phase-chain check, with unresolved indices when applicable. -/
  phaseCheck : chain.Verification
  /-- The phase check uses the same retained directional attempt results. -/
  phaseCheck_eq : phaseCheck = chain.verify
  /-- The original coarse mesh's comparison to the actual common initial assembly. -/
  initialCheck : EndpointCheck initial first firstMesh planeBudget
  /-- The initial attachment was computed on the actual common initial assembly. -/
  initialCheck_eq : initialCheck = checkEndpoint initial first firstMesh planeBudget
  /-- The original terminal mesh's comparison to the actual common terminal assembly. -/
  terminalCheck : EndpointCheck terminal last lastMesh planeBudget
  /-- The terminal attachment was computed on the actual common terminal assembly. -/
  terminalCheck_eq : terminalCheck = checkEndpoint terminal last lastMesh planeBudget

/-- Attempt the complete original-mesh comparison with automatically chosen endpoint cut candidates.

The original common partition and clock bank are each built once.
The plane budget limits each endpoint's alternative cut checks, after
trying exact indexed physical agreement on that same endpoint.
-/
public def compareHomotopy (planeBudget : Nat := 16) : HomotopyComparison firstMesh lastMesh planeBudget :=
  let shared := firstInput.partition.common lastInput.partition
  let samples := Samples.build first.sections last.sections shared first.proper
  let initial := (samples.atTime 0).checkMesh first.proper
  let terminal := (samples.atTime 1).checkMesh first.proper
  let phases := Samples.PhaseMeshes.build samples first.proper
  let chain := Samples.PhaseMeshes.Chain.build phases
  ⟨shared, rfl, samples, rfl, initial, rfl, terminal, rfl, phases, rfl, chain, rfl, chain.verify, rfl,
    checkEndpoint initial first firstMesh planeBudget, rfl,
    checkEndpoint terminal last lastMesh planeBudget, rfl⟩

/-- Read equality of the original Euler counts from both exact attachments and their checked phase chain. -/
public def HomotopyComparison.euler? {planeBudget : Nat}
    (comparison : HomotopyComparison firstMesh lastMesh planeBudget) :
    Option (PLift (firstMesh.euler = lastMesh.euler)) :=
  match comparison.initialCheck, comparison.terminalCheck, comparison.phaseCheck with
  | .checked start firstReceipt _, .checked finish lastReceipt _, .agrees phases =>
    match firstReceipt.euler? with
    | none => none
    | some firstPaid =>
      match lastReceipt.euler? with
      | none => none
      | some lastPaid =>
        let across := phases.endpointEuler_eq start finish (by decide +kernel) (by decide +kernel)
        some ⟨firstPaid.down.trans (across.trans lastPaid.down.symm)⟩
  | _, _, _ => none

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
