module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialPlacement
public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Stage.Local
import Purelib.Data.List.Membership

/-! # Focused conformance of a rooted source mesh to the original target cones -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.RadialSweep

open Purelib.Data.List.Membership (mem_cons)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (OnSide Stage faceCorners)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open TargetCones (Crossing)

variable {box : Box} {input nextInput : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {mesh : SectionMesh proposal} {next : Prepared nextInput equation}
  {center : Vector3 Rational}

set_option genInjectivity false in
/-- A rooted spatial subdivision and the planes already conformed on each exact original parent.

A local conformance certificate applies to all current descendants of its
own original source face. Subdivision at an adjacent face retains such a
certificate through the actual immediate-parent coordinates.
-/
public structure State (mesh : SectionMesh proposal) where
  /-- The exact current rooted source subdivision. -/
  stage : Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal)
  /-- The processed planes and their original source parent occurrences. -/
  processed : List (Fin prepared.flat.faceCount × Plane3 Rational)
  /-- Each prior local cut preserves its side predicate on all descendants of its original source parent. -/
  conforms : ∀ checked ∈ processed, ∀ child, stage.parent child = checked.1 →
    OnSide checked.2 (faceCorners stage.owner stage.point child)

namespace State

/-- Start with the same original source mesh and no conformed cuts. -/
public def start (mesh : SectionMesh proposal) : State mesh :=
  ⟨Stage.start mesh.manifold.incidence (AffineFaceCut.oldPosition prepared proposal), [],
    fun _ absent => nomatch absent⟩

variable {saved : State mesh} {cones : TargetCones next center}

set_option genInjectivity false in
/-- A real current source triangle that crosses an original target cone facet. -/
public structure Request (saved : State mesh) (cones : TargetCones next center) where
  /-- The actual current child whose barycenter and corner force the cut. -/
  child : Fin saved.stage.faceCount
  /-- The selected original target facet and actual source corner with a strictly negative level. -/
  crossing : Crossing cones (faceCorners saved.stage.owner saved.stage.point child)

namespace Request

/-- The actual original source parent of this crossed child. -/
@[expose] public def parent (request : Request saved cones) : Fin prepared.flat.faceCount :=
  saved.stage.parent request.child

/-- The original current child straddles a plane that is fresh on its own parent. -/
public theorem fresh (request : Request saved cones) :
    (request.parent, request.crossing.plane) ∉ saved.processed :=
  fun found => request.crossing.straddles (saved.conforms _ found request.child rfl)

/-- Select all the actual current descendants of the crossed child's original parent. -/
@[expose] public def focus (request : Request saved cones) (child : Fin saved.stage.faceCount) : Bool :=
  decide (saved.stage.parent child = request.parent)

/-- Conform only the child's original source parent; shared source edges still split in both occurrences. -/
public def cut (request : Request saved cones) : Stage.LocalStep saved.stage request.crossing.plane request.focus :=
  saved.stage.cutLocal request.crossing.plane request.focus

/-- Advance with the retained locally conformed step and keep its previous local certificates.

The supplied step is the actual scheduled cut. Advancing reads its
cached coordinate and incidence banks without executing the cut again.
-/
public def accept (request : Request saved cones)
    (step : Stage.LocalStep saved.stage request.crossing.plane request.focus) (_reads : step = request.cut)
    (ready : step.Accepted) : State mesh where
  stage := step.accept ready
  processed := (request.parent, request.crossing.plane) :: saved.processed
  conforms := by
    intro checked member child reads
    rcases mem_cons.mp member with same | earlier
    · cases same
      apply step.accept_conforms ready child
      apply decide_eq_true
      exact (step.accept_parent ready child).symm.trans reads
    · exact step.accept_priorConforms ready checked.2 (fun parent => parent = checked.1)
        (saved.conforms checked earlier) child reads

end Request

/-- The retained first current child of this original source parent that still needs attention. -/
public abbrev Pending (saved : State mesh) (cones : TargetCones next center) (parent : Fin prepared.flat.faceCount) :=
  (child : { child : Fin saved.stage.faceCount // saved.stage.parent child = parent }) ×
    { tested : cones.Inspection (faceCorners saved.stage.owner saved.stage.point child.val) //
      match tested with
      | .placed _ => False
      | _ => True }

/-- Read the actual descendant tests in their source order until one needs attention. -/
private def firstPendingOf (saved : State mesh) (cones : TargetCones next center)
    (parent : Fin prepared.flat.faceCount) : List (Fin saved.stage.faceCount) → Option (saved.Pending cones parent)
  | [] => none
  | child :: rest =>
    if atParent : saved.stage.parent child = parent then
      match cones.inspectTriangle (faceCorners saved.stage.owner saved.stage.point child) with
      | .placed _ => firstPendingOf saved cones parent rest
      | .crossing failed => some ⟨⟨child, atParent⟩, ⟨.crossing failed, True.intro⟩⟩
      | .uncovered failed => some ⟨⟨child, atParent⟩, ⟨.uncovered failed, True.intro⟩⟩
      | .centerSign target value reads failed =>
        some ⟨⟨child, atParent⟩, ⟨.centerSign target value reads failed, True.intro⟩⟩
      | .ray target original failed => some ⟨⟨child, atParent⟩, ⟨.ray target original failed, True.intro⟩⟩
    else firstPendingOf saved cones parent rest

/-- Inspect the actual current descendants of one original source face in their retained stage order. -/
public def firstPending (saved : State mesh) (cones : TargetCones next center) (parent : Fin prepared.flat.faceCount) :
    Option (saved.Pending cones parent) :=
  firstPendingOf saved cones parent (List.ofFn fun child => child)

end State

set_option genInjectivity false in
/-- The actual stopped or finished source subdivision and its remaining centered projection obligations. -/
public inductive Stop (saved : State mesh) (cones : TargetCones next center) where
  /-- Every current original source child has a retained centered image. -/
  | complete (survey : RadialSurvey saved.stage cones) (ready : ∀ child, survey.Placed child)
  /-- Final verification retains every unresolved original child and the first failed check. -/
  | unresolved (survey : RadialSurvey saved.stage cones) (child : Fin saved.stage.faceCount)
      (failed : ¬ survey.Placed child)
  /-- A current child requires a cut after the submitted cut budget was used. -/
  | exhausted (request : State.Request saved cones) (survey : RadialSurvey saved.stage cones)
  /-- The actual focused cut endpoint retained a child still straddling the new plane. -/
  | straddles (request : State.Request saved cones)
      (step : Stage.LocalStep saved.stage request.crossing.plane request.focus) (reads : step = request.cut)
      (child : Fin step.run.triangulation.2.1)
      (failed : ¬ (step.selected.get (step.run.faceParent child) = true →
        OnSide request.crossing.plane (faceCorners step.run.triangulation.2.2 step.run.point child)))
  /-- A focused cut retained an actual failed convex placement in an immediate original parent. -/
  | coordinates (request : State.Request saved cones)
      (step : Stage.LocalStep saved.stage request.crossing.plane request.focus) (reads : step = request.cut)
      (child : Fin step.run.triangulation.2.1) (failed : ¬ (step.coordinates.get child).Ready)

/-- Inspect the complete actual final subdivision with the shared centered image reader. -/
public def finish (saved : State mesh) (cones : TargetCones next center) : Stop saved cones :=
  let survey := RadialSurvey.inspect saved.stage cones
  match survey.verify with
  | .valid ready => .complete survey ready
  | .invalid child failed => .unresolved survey child failed

/-- The actual terminal state, its unused cut allowance, and its exact finished or stopped check. -/
public abbrev Result (mesh : SectionMesh proposal) (cones : TargetCones next center) :=
  (saved : State mesh) × Nat × Stop saved cones

/-- Settle one original source parent, spending one round for each actual submitted local cut. -/
private def settle (cones : TargetCones next center) (parent : Fin prepared.flat.faceCount) :
    (fuel : Nat) → (saved : State mesh) → Sum (State mesh × Nat) (Result mesh cones)
  | fuel, saved =>
    match saved.firstPending cones parent with
    | none => .inl (saved, fuel)
    | some ⟨child, tested⟩ =>
      match tested.val with
      | .crossing crossed =>
        let request : State.Request saved cones := ⟨child.val, crossed⟩
        match fuel with
        | 0 => .inr ⟨saved, 0, .exhausted request (RadialSurvey.inspect saved.stage cones)⟩
        | fuel + 1 =>
          let cut := request.cut
          match cut.outcome with
          | .straddles child failed => .inr ⟨saved, fuel, .straddles request cut rfl child failed⟩
          | .coordinates child failed => .inr ⟨saved, fuel, .coordinates request cut rfl child failed⟩
          | .accepted ready => settle cones parent fuel (request.accept cut rfl ready)
      | _ => .inr ⟨saved, fuel, finish saved cones⟩

/-- Inspect each original source parent in order, then inspect the actual shared endpoint. -/
private def sweepFrom (cones : TargetCones next center) :
    (scope : List (Fin prepared.flat.faceCount)) → (fuel : Nat) → (saved : State mesh) → Result mesh cones
  | [], fuel, saved => ⟨saved, fuel, finish saved cones⟩
  | parent :: rest, fuel, saved =>
    match settle cones parent fuel saved with
    | .inl (nextStage, left) => sweepFrom cones rest left nextStage
    | .inr stopped => stopped

/-- Continue the exact original-parent sweep from a retained checked source subdivision. -/
public def resume (saved : State mesh) (cones : TargetCones next center) (budget : Nat) : Result mesh cones :=
  sweepFrom cones (List.ofFn fun parent => parent) budget saved

/-- Refine the original source locally by exact normalized target cone planes within the submitted cut allowance.

Each conformed plane applies only to the original parent of its actual
crossed child. Both incidences of any marked source edge stay paired.
The final retained image bank checks the actual full spatial subdivision.
-/
public def sweep (mesh : SectionMesh proposal) (cones : TargetCones next center) (budget : Nat) : Result mesh cones :=
  resume (State.start mesh) cones budget

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.RadialSweep
