module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RegionComparison
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RepairSweep

/-! # Compare the actual terminal meshes of the source transfer sweep -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.RightFacetSweep

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input nextInput : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {mesh : SectionMesh proposal} {next : Prepared nextInput equation}
  {nextProposal : MeshProposal next.flat.source} {shared : CommonRefinement input.partition nextInput.partition}
  {original : Fin prepared.flat.faceCount → Fin 3 → Rational}
  {state : State (mesh := mesh) next shared original} {remaining : Nat}

namespace Terminal

/-- Only a placed terminal stage has the retained projection data for a whole-mesh comparison.

The original terminal result remains available in every case. A placed
result yields the typed mesh comparison on its own target bank.
-/
@[expose] public def ProjectedComparison (finish : Terminal state remaining)
    (rightMesh : SectionMesh nextProposal) : Type _ :=
  match finish with
  | .observed (.placed _ _ bank ready) => TargetBank.ComparisonOutcome bank ready rightMesh
  | _ => PUnit

/-- Use the already retained transferred children and joined source seams for a placed stage. -/
public def compare (finish : Terminal state remaining) (rightMesh : SectionMesh nextProposal) :
    finish.ProjectedComparison rightMesh := by
  cases finish with
  | observed result =>
    cases result
    case placed accepted joined bank ready => exact bank.compare ready rightMesh joined
    all_goals exact PUnit.unit
  | repair => exact PUnit.unit
  | exhausted => exact PUnit.unit

end Terminal

namespace Trace

set_option genInjectivity false in
/-- A terminal transfer inspection and the comparison of its already placed original meshes. -/
public structure ComparisonAt (mesh : SectionMesh proposal) (rightMesh : SectionMesh nextProposal)
    (shared : CommonRefinement input.partition nextInput.partition)
    (original : Fin prepared.flat.faceCount → Fin 3 → Rational) where
  /-- The terminal right-facet transfer state. -/
  endpoint : State (mesh := mesh) next shared original
  /-- The remaining fuel budget at termination. -/
  left : Nat
  /-- The terminal inspection outcome at that endpoint and remaining budget. -/
  terminal : Terminal endpoint left
  /-- The whole-mesh comparison when the terminal outcome is placed. -/
  comparison : terminal.ProjectedComparison rightMesh

/-- Read the final original stage and compare it when the retained placement succeeded.

The result keeps the exact terminal state, remaining budget and
original stop reason together with any subsequent comparison.
-/
public def compare (trace : Trace state remaining) (rightMesh : SectionMesh nextProposal) :
    ComparisonAt (next := next) mesh rightMesh shared original :=
  let finish := trace.result state
  ⟨finish.1, finish.2.1, finish.2.2, finish.2.2.compare rightMesh⟩

end Trace
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.RightFacetSweep
