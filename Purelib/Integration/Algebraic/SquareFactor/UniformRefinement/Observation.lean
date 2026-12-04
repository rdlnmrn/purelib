module

public import Purelib.Integration.Algebraic.SquareFactor.UniformRefinement.Compilation
import Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Data.Rat.Geometric.QuarterRadius

/-!
# Synchronized refinement from recorded original mesh selection and cells

Selection returns the actual original prepared mesh bank and its complete
request identity. Subsequent cell queries carry that same selection and
consume its cached prepared edges. Assembly uses the original synchronization
and refinement constructors with their retained identities, so replay performs
neither mesh selection nor root and polynomial evaluations.
-/

public section

namespace Purelib.Integration.Algebraic.SquareFactor.UniformRefinement

open Purelib
open Purelib.Curves.Hyperelliptic.Differentials
open Purelib.Computation.Query

namespace Observation

universe v

variable {polynomial : SquareFactor.GaussianPolynomial} {request : SquareFactor.Request}
  {prepared : SquareFactor.Prepared polynomial request} {segment : PathInput.Segment}
  {data : PathInput.Data prepared segment} {safe : data.Safe}

/-- The actual original selected mesh bank with its exact parents, diameter and minimum-depth construction identity. -/
abbrev Selection (parents : List (OwnedCells.Cell safe)) (diameter : Coordinate)
    (positive : 0 < diameter) (minimum : Nat) :=
  {selected : SelectedMeshes parents diameter minimum // selected = selectMeshes parents diameter positive minimum}

set_option genInjectivity false in
/-- Original mesh selection or a cell request on the actual returned selected mesh bank. -/
inductive Question (parents : List (OwnedCells.Cell safe)) (diameter : Coordinate)
    (positive : 0 < diameter) (minimum : Nat) where
  /-- Prepare and select the original parents' common mesh bank. -/ | select
  /-- Request the actual retained bank's cell root or polynomial reading at its original ordered position. -/ | cell
      (selected : Selection parents diameter positive minimum)
      (question : OwnedCells.Compilation.Question selected.val.meshes.edges)

/-- Compare stages and cell positions using the original selected-bank identity instead of comparing functions. -/
instance {parents : List (OwnedCells.Cell safe)} {diameter : Coordinate} {positive : 0 < diameter} {minimum : Nat} :
    DecidableEq (Question parents diameter positive minimum) := fun left right =>
  match left, right with
  | .select, .select => .isTrue rfl
  | .cell ⟨selected, selectedEq⟩ question, .cell ⟨other, otherEq⟩ otherQuestion => by
      cases selectedEq
      cases otherEq
      exact if same : question = otherQuestion then
        .isTrue (congrArg (Question.cell ⟨_, rfl⟩) same)
      else .isFalse (fun equal => by cases equal; exact same rfl)
  | .select, .cell _ _ => .isFalse (fun equal => by cases equal)
  | .cell _ _, .select => .isFalse (fun equal => by cases equal)

set_option genInjectivity false in
/-- The original selected bank or a complete owned cell reply from that same actual retained selection. -/
inductive Reply (parents : List (OwnedCells.Cell safe)) (diameter : Coordinate)
    (positive : 0 < diameter) (minimum : Nat) where
  /-- Retain the actual original selected mesh bank with its construction identity. -/ | selected
      (cached : Selection parents diameter positive minimum)
  /-- Retain the same selected bank and its exact owned cell reply. -/ | cell
      (selected : Selection parents diameter positive minimum)
      (reply : OwnedCells.Compilation.Reply selected.val.meshes.edges)

set_option genInjectivity false in
/-- A reply has the wrong selection/cell stage or violates the original ordered cell checking boundary. -/
inductive Invalidity where
  /-- Original mesh selection received a cell reading. -/ | expectedSelection
  /-- Cell construction received a selected mesh instead of its cell reading. -/ | expectedCell
  /-- Retain the original cell invalidity and exact retained list position. -/ | cell
      (invalid : OwnedCells.Compilation.Invalidity)

/-- The actual synchronized expansion with identity to its same original parents and full resolution request. -/
abbrev Realization (parents : List (OwnedCells.Cell safe)) (diameter : Coordinate)
    (positive : 0 < diameter) (minimum : Nat) :=
  {result : Synchronized parents diameter minimum // result = synchronize parents diameter positive minimum}

/-- Execute original mesh selection or the actual returned bank's source request, without selecting a second bank. -/
def answer (parents : List (OwnedCells.Cell safe)) (diameter : Coordinate)
    (positive : 0 < diameter) (minimum : Nat) :
    Question parents diameter positive minimum → Reply parents diameter positive minimum
  | .select => .selected ⟨selectMeshes parents diameter positive minimum, rfl⟩
  | .cell selected question => .cell selected (MeshBank.Compilation.answer selected.val.meshes question)

/-- Retained selections belong to the same original parents and exact full mesh-selection request. -/
private theorem selection_eq {parents : List (OwnedCells.Cell safe)} {diameter : Coordinate}
    {positive : 0 < diameter} {minimum : Nat} (first second : Selection parents diameter positive minimum) :
    first = second := by
  cases first with
  | mk first firstEq =>
      cases second with
      | mk second secondEq =>
          cases firstEq
          cases secondEq
          rfl

/-- Forward a cell request on the actual selected bank and retain an immediate wrong-stage failure. -/
private def readCell {m : Type 1 → Type v} [Monad m]
    (parents : List (OwnedCells.Cell safe)) (diameter : Coordinate)
    (positive : 0 < diameter) (minimum : Nat) (selected : Selection parents diameter positive minimum)
    (read : Question parents diameter positive minimum → m (Reply parents diameter positive minimum))
    (question : OwnedCells.Compilation.Question selected.val.meshes.edges) :
    ExceptT Invalidity m (OwnedCells.Compilation.Reply selected.val.meshes.edges) :=
  ExceptT.mk do
    let reply ← read (.cell selected question)
    pure (match reply with
      | .selected _ => .error .expectedCell
      | .cell retained actual => .ok (selection_eq retained selected ▸ actual))

/-- Assemble the original synchronization from the actual selected bank and its returned compiled expansion cache. -/
private def assemble {parents : List (OwnedCells.Cell safe)} {diameter : Coordinate}
    {positive : 0 < diameter} {minimum : Nat} (selected : Selection parents diameter positive minimum)
    (cached : MeshBank.Compilation.Realization selected.val.meshes) : Realization parents diameter positive minimum :=
  ⟨Synchronized.ofMeshes selected.val cached.val cached.property,
    Synchronized.ofMeshes_eq_synchronize selected.val selected.property cached.val cached.property⟩

/-- Compile the selected bank with the supplied reader, retaining its exact returned cell cache. -/
private def cellsUsing {m : Type 1 → Type v} [Monad m]
    (parents : List (OwnedCells.Cell safe)) (diameter : Coordinate)
    (positive : 0 < diameter) (minimum : Nat) (selected : Selection parents diameter positive minimum)
    (read : Question parents diameter positive minimum → m (Reply parents diameter positive minimum)) :
    m (Except Invalidity (Realization parents diameter positive minimum)) := do
  let result ← (MeshBank.Compilation.compileUsing selected.val.meshes
    (readCell parents diameter positive minimum selected read)).run
  pure (match result with
    | .error invalid => .error invalid
    | .ok (.error invalid) => .error (.cell invalid)
    | .ok (.ok cached) => .ok (assemble selected cached))

/-- Synchronize the original parents using one shared finite reader for selection and cells.

Selection and cell failures stop the same monadic procedure immediately.
Successful assembly uses the actual selected mesh bank and its returned
compiled cache with their original parent and request identities.
-/
def synchronizeUsing {m : Type 1 → Type v} [Monad m]
    (parents : List (OwnedCells.Cell safe)) (diameter : Coordinate)
    (positive : 0 < diameter) (minimum : Nat)
    (read : Question parents diameter positive minimum → m (Reply parents diameter positive minimum)) :
    m (Except Invalidity (Realization parents diameter positive minimum)) := do
  let reply ← read .select
  match reply with
  | .cell _ _ => pure (.error .expectedSelection)
  | .selected selected => cellsUsing parents diameter positive minimum selected read

/-- Record original mesh selection and every reached cell callback with the complete synchronized result. -/
def synchronize (parents : List (OwnedCells.Cell safe)) (diameter : Coordinate)
    (positive : 0 < diameter) (minimum : Nat) :
    Protocol (Question parents diameter positive minimum) (Reply parents diameter positive minimum)
      (Except Invalidity (Realization parents diameter positive minimum)) :=
  synchronizeUsing parents diameter positive minimum Protocol.query

/-- Successful synchronization retains exactly the original complete synchronized result. -/
private theorem realization_eq {parents : List (OwnedCells.Cell safe)} {diameter : Coordinate}
    {positive : 0 < diameter} {minimum : Nat} (actual : Realization parents diameter positive minimum) :
    actual = ⟨UniformRefinement.synchronize parents diameter positive minimum, rfl⟩ := by
  cases actual with
  | mk result same =>
      cases same
      rfl

/-- Pointwise original cell replies preserve the actual selected bank and its returned cache. -/
private theorem cellsUsing_returns {m : Type 1 → Type v} [Monad m] (laws : Protocol.Returns m)
    (parents : List (OwnedCells.Cell safe)) (diameter : Coordinate)
    (positive : 0 < diameter) (minimum : Nat) (selected : Selection parents diameter positive minimum)
    (read : Question parents diameter positive minimum → m (Reply parents diameter positive minimum))
    (correct : ∀ question, laws.Holds (read question) (answer parents diameter positive minimum question)) :
    laws.Holds (cellsUsing parents diameter positive minimum selected read)
      (.ok ⟨UniformRefinement.synchronize parents diameter positive minimum, rfl⟩) := by
  have cells := MeshBank.Compilation.compileUsing_returns (laws.exceptT Invalidity) selected.val.meshes
    (readCell parents diameter positive minimum selected read) (fun question => by
      change laws.Holds (read (.cell selected question) >>= fun reply => pure ((match reply with
        | .selected _ => .error Invalidity.expectedCell
        | .cell retained actual => .ok (selection_eq retained selected ▸ actual)) :
          Except Invalidity (OwnedCells.Compilation.Reply selected.val.meshes.edges))) _
      apply laws.bind (correct (.cell selected question))
      exact laws.pure _)
  change laws.Holds ((MeshBank.Compilation.compileUsing selected.val.meshes
      (readCell parents diameter positive minimum selected read)).run >>= fun result => pure ((match result with
    | .error invalid => .error invalid
    | .ok (.error invalid) => .error (.cell invalid)
    | .ok (.ok cached) => .ok (assemble selected cached)) :
      Except Invalidity (Realization parents diameter positive minimum))) _
  apply laws.bind cells
  have same := realization_eq (assemble selected ⟨selected.val.meshes.compile, rfl⟩)
  change laws.Holds (pure (Except.ok (ε := Invalidity) (assemble selected ⟨selected.val.meshes.compile, rfl⟩))) _
  rewrite [same]
  exact laws.pure _

/-- Pointwise original selection and cell replies preserve the complete original synchronization. -/
theorem synchronizeUsing_returns {m : Type 1 → Type v} [Monad m] (laws : Protocol.Returns m)
    (parents : List (OwnedCells.Cell safe)) (diameter : Coordinate)
    (positive : 0 < diameter) (minimum : Nat)
    (read : Question parents diameter positive minimum → m (Reply parents diameter positive minimum))
    (correct : ∀ question, laws.Holds (read question) (answer parents diameter positive minimum question)) :
    laws.Holds (synchronizeUsing parents diameter positive minimum read)
      (.ok ⟨UniformRefinement.synchronize parents diameter positive minimum, rfl⟩) := by
  change laws.Holds (read .select >>= fun reply => match reply with
    | .cell _ _ => pure (.error Invalidity.expectedSelection)
    | .selected selected => cellsUsing parents diameter positive minimum selected read) _
  apply laws.bind (correct .select)
  exact cellsUsing_returns laws parents diameter positive minimum _ read correct

/-- Original selection and cell replies retain the same synchronization and its complete defining identity. -/
theorem synchronize_value (parents : List (OwnedCells.Cell safe)) (diameter : Coordinate)
    (positive : 0 < diameter) (minimum : Nat) :
    ((synchronize parents diameter positive minimum).run (answer parents diameter positive minimum)).value =
      .ok ⟨UniformRefinement.synchronize parents diameter positive minimum, rfl⟩ :=
  synchronizeUsing_returns (Protocol.Returns.ofRun (answer parents diameter positive minimum))
    parents diameter positive minimum Protocol.query (fun _ => rfl)

/-- Complete synchronization preserves the original result and every reached selection and cell request in order. -/
theorem synchronize_execution (parents : List (OwnedCells.Cell safe)) (diameter : Coordinate)
    (positive : 0 < diameter) (minimum : Nat) :
    let computation := synchronize parents diameter positive minimum
    let oracle := answer parents diameter positive minimum
    computation.run oracle =
      ⟨.ok ⟨UniformRefinement.synchronize parents diameter positive minimum, rfl⟩, (computation.run oracle).trace⟩ :=
  Basic.Execution.ext (synchronize_value parents diameter positive minimum) rfl

/-- Replay reconstructs the same synchronized refinement from saved mesh selection and cell caches only. -/
theorem synchronize_replay (parents : List (OwnedCells.Cell safe)) (diameter : Coordinate)
    (positive : 0 < diameter) (minimum : Nat) :
    let computation := synchronize parents diameter positive minimum
    let oracle := answer parents diameter positive minimum
    computation.replayExact (computation.run oracle).trace =
      .ok (.ok ⟨UniformRefinement.synchronize parents diameter positive minimum, rfl⟩) :=
  ((synchronize parents diameter positive minimum).replayExact_run _).trans
    (congrArg Except.ok (synchronize_value parents diameter positive minimum))

/-- Outside-request changes preserve the whole original synchronization and chronological source trace. -/
theorem payload_erasure {Payload : Type} (parents : List (OwnedCells.Cell safe)) (diameter : Coordinate)
    (positive : 0 < diameter) (minimum : Nat) (payload : Payload)
    (outside : Payload → Question parents diameter positive minimum → Reply parents diameter positive minimum) :
    let computation := synchronize parents diameter positive minimum
    let oracle := answer parents diameter positive minimum
    computation.run (Boundary.Trace.overlay (computation.run oracle).trace (outside payload)) =
      computation.run oracle :=
  Protocol.annotation_erasure (synchronize parents diameter positive minimum)
    (answer parents diameter positive minimum) payload outside

/-- The target refinement with identity to its original parent widths, request and complete cached construction. -/
abbrev RefinementRealization (parentDepth : Nat) (parents : List (OwnedCells.Cell safe))
    (parentWidths : ∀ parent ∈ parents,
      parent.edge.span.width ^ 2 = quarterRadius 1 parentDepth)
    (target : Coordinate) (positive : 0 < target) :=
  {result : Refined parentDepth parents target //
    result = refine parentDepth parents parentWidths target positive}

/-- Source questions at the exact supplied target resolution and original additional minimum depth. -/
abbrev RefinementQuestion (parentDepth : Nat) (parents : List (OwnedCells.Cell safe))
    {target : Coordinate} (resolution : Accuracy.Resolution data 1 target) :=
  Question parents resolution.rootDiameter resolution.rootDiameterPositive (resolution.minimumDepth - parentDepth)

/-- Original selection and cell receipts at the same retained target resolution. -/
abbrev RefinementReply (parentDepth : Nat) (parents : List (OwnedCells.Cell safe))
    {target : Coordinate} (resolution : Accuracy.Resolution data 1 target) :=
  Reply parents resolution.rootDiameter resolution.rootDiameterPositive (resolution.minimumDepth - parentDepth)

/-- Execute a target-refinement source request using the supplied original resolution instead of recomputing it. -/
def refineAnswer (parentDepth : Nat) (parents : List (OwnedCells.Cell safe))
    {target : Coordinate} (resolution : Accuracy.Resolution data 1 target) :
    RefinementQuestion parentDepth parents resolution → RefinementReply parentDepth parents resolution :=
  answer parents resolution.rootDiameter resolution.rootDiameterPositive (resolution.minimumDepth - parentDepth)

/-- Assemble the original target refinement from its exact returned synchronization and retained resolution identity. -/
private def assembleRefinement (parentDepth : Nat) (parents : List (OwnedCells.Cell safe))
    (parentWidths : ∀ parent ∈ parents,
      parent.edge.span.width ^ 2 = quarterRadius 1 parentDepth)
    (target : Coordinate) (positive : 0 < target) (resolution : Accuracy.Resolution data 1 target)
    (resolutionEq : resolution = Accuracy.resolve safe 1 (by decide) target positive)
    (cached : Realization parents resolution.rootDiameter resolution.rootDiameterPositive
      (resolution.minimumDepth - parentDepth)) :
    RefinementRealization parentDepth parents parentWidths target positive :=
  ⟨Refined.ofSynchronized parentDepth parents parentWidths target resolution cached.val,
    Refined.ofSynchronized_eq_refine parentDepth parents parentWidths target positive
      resolution resolutionEq cached.val cached.property⟩

/-- Refine the original parents using their retained request and a shared finite reader. -/
def refineUsing {m : Type 1 → Type v} [Monad m]
    (parentDepth : Nat) (parents : List (OwnedCells.Cell safe))
    (parentWidths : ∀ parent ∈ parents,
      parent.edge.span.width ^ 2 = quarterRadius 1 parentDepth)
    (target : Coordinate) (positive : 0 < target) (resolution : Accuracy.Resolution data 1 target)
    (resolutionEq : resolution = Accuracy.resolve safe 1 (by decide) target positive)
    (read : RefinementQuestion parentDepth parents resolution → m (RefinementReply parentDepth parents resolution)) :
    m (Except Invalidity (RefinementRealization parentDepth parents parentWidths target positive)) := do
  let result ← synchronizeUsing parents resolution.rootDiameter resolution.rootDiameterPositive
    (resolution.minimumDepth - parentDepth) read
  pure (result.map (assembleRefinement parentDepth parents parentWidths target positive resolution resolutionEq))

/-- Record the original target refinement with every mesh-selection and ordered cell source request. -/
def refine (parentDepth : Nat) (parents : List (OwnedCells.Cell safe))
    (parentWidths : ∀ parent ∈ parents,
      parent.edge.span.width ^ 2 = quarterRadius 1 parentDepth)
    (target : Coordinate) (positive : 0 < target) (resolution : Accuracy.Resolution data 1 target)
    (resolutionEq : resolution = Accuracy.resolve safe 1 (by decide) target positive) :
    Protocol (RefinementQuestion parentDepth parents resolution) (RefinementReply parentDepth parents resolution)
      (Except Invalidity (RefinementRealization parentDepth parents parentWidths target positive)) :=
  refineUsing parentDepth parents parentWidths target positive resolution resolutionEq Protocol.query

/-- A successful refinement realization retains the original complete target-refinement result. -/
private theorem refinementRealization_eq {parentDepth : Nat} {parents : List (OwnedCells.Cell safe)}
    {parentWidths : ∀ parent ∈ parents,
      parent.edge.span.width ^ 2 = quarterRadius 1 parentDepth}
    {target : Coordinate} {positive : 0 < target}
    (actual : RefinementRealization parentDepth parents parentWidths target positive) :
    actual = ⟨UniformRefinement.refine parentDepth parents parentWidths target positive, rfl⟩ := by
  cases actual with
  | mk result same =>
      cases same
      rfl

/-- Pointwise original target replies preserve the original refinement and all executable caches. -/
theorem refineUsing_returns {m : Type 1 → Type v} [Monad m] (laws : Protocol.Returns m)
    (parentDepth : Nat) (parents : List (OwnedCells.Cell safe))
    (parentWidths : ∀ parent ∈ parents,
      parent.edge.span.width ^ 2 = quarterRadius 1 parentDepth)
    (target : Coordinate) (positive : 0 < target) (resolution : Accuracy.Resolution data 1 target)
    (resolutionEq : resolution = Accuracy.resolve safe 1 (by decide) target positive)
    (read : RefinementQuestion parentDepth parents resolution → m (RefinementReply parentDepth parents resolution))
    (correct : ∀ question, laws.Holds (read question) (refineAnswer parentDepth parents resolution question)) :
    laws.Holds (refineUsing parentDepth parents parentWidths target positive resolution resolutionEq read)
      (.ok ⟨UniformRefinement.refine parentDepth parents parentWidths target positive, rfl⟩) := by
  change laws.Holds (synchronizeUsing parents resolution.rootDiameter resolution.rootDiameterPositive
    (resolution.minimumDepth - parentDepth) read >>= fun result => pure (result.map
      (assembleRefinement parentDepth parents parentWidths target positive resolution resolutionEq))) _
  apply laws.bind (synchronizeUsing_returns laws parents resolution.rootDiameter resolution.rootDiameterPositive
    (resolution.minimumDepth - parentDepth) read correct)
  have same := refinementRealization_eq
    (assembleRefinement parentDepth parents parentWidths target positive resolution resolutionEq
      ⟨UniformRefinement.synchronize parents resolution.rootDiameter resolution.rootDiameterPositive
        (resolution.minimumDepth - parentDepth), rfl⟩)
  change laws.Holds (pure (Except.ok (ε := Invalidity)
    (assembleRefinement parentDepth parents parentWidths target positive
    resolution resolutionEq ⟨UniformRefinement.synchronize parents resolution.rootDiameter
      resolution.rootDiameterPositive (resolution.minimumDepth - parentDepth), rfl⟩))) _
  rewrite [same]
  exact laws.pure _

/-- Original target replies return the same refinement with its exact original identity certificate. -/
theorem refine_value (parentDepth : Nat) (parents : List (OwnedCells.Cell safe))
    (parentWidths : ∀ parent ∈ parents,
      parent.edge.span.width ^ 2 = quarterRadius 1 parentDepth)
    (target : Coordinate) (positive : 0 < target) (resolution : Accuracy.Resolution data 1 target)
    (resolutionEq : resolution = Accuracy.resolve safe 1 (by decide) target positive) :
    ((refine parentDepth parents parentWidths target positive resolution resolutionEq).run
      (refineAnswer parentDepth parents resolution)).value =
      .ok ⟨UniformRefinement.refine parentDepth parents parentWidths target positive, rfl⟩ :=
  refineUsing_returns (Protocol.Returns.ofRun (refineAnswer parentDepth parents resolution))
    parentDepth parents parentWidths target positive resolution resolutionEq Protocol.query (fun _ => rfl)

/-- Complete target-refinement execution preserves its original result and chronological selection and cell trace. -/
theorem refine_execution (parentDepth : Nat) (parents : List (OwnedCells.Cell safe))
    (parentWidths : ∀ parent ∈ parents,
      parent.edge.span.width ^ 2 = quarterRadius 1 parentDepth)
    (target : Coordinate) (positive : 0 < target) (resolution : Accuracy.Resolution data 1 target)
    (resolutionEq : resolution = Accuracy.resolve safe 1 (by decide) target positive) :
    let computation := refine parentDepth parents parentWidths target positive resolution resolutionEq
    let oracle := refineAnswer parentDepth parents resolution
    computation.run oracle =
      ⟨.ok ⟨UniformRefinement.refine parentDepth parents parentWidths target positive, rfl⟩,
        (computation.run oracle).trace⟩ :=
  Basic.Execution.ext (refine_value parentDepth parents parentWidths target positive resolution resolutionEq) rfl

/-- Replay of saved target-refinement replies reconstructs the same original caches without any source callback. -/
theorem refine_replay (parentDepth : Nat) (parents : List (OwnedCells.Cell safe))
    (parentWidths : ∀ parent ∈ parents,
      parent.edge.span.width ^ 2 = quarterRadius 1 parentDepth)
    (target : Coordinate) (positive : 0 < target) (resolution : Accuracy.Resolution data 1 target)
    (resolutionEq : resolution = Accuracy.resolve safe 1 (by decide) target positive) :
    let computation := refine parentDepth parents parentWidths target positive resolution resolutionEq
    let oracle := refineAnswer parentDepth parents resolution
    computation.replayExact (computation.run oracle).trace =
      .ok (.ok ⟨UniformRefinement.refine parentDepth parents parentWidths target positive, rfl⟩) :=
  ((refine parentDepth parents parentWidths target positive resolution resolutionEq).replayExact_run _).trans
    (congrArg Except.ok
      (refine_value parentDepth parents parentWidths target positive resolution resolutionEq))

/-- Changes outside reached target-refinement requests preserve the whole original result and ordered callback log. -/
theorem refine_payload_erasure {Payload : Type} (parentDepth : Nat) (parents : List (OwnedCells.Cell safe))
    (parentWidths : ∀ parent ∈ parents,
      parent.edge.span.width ^ 2 = quarterRadius 1 parentDepth)
    (target : Coordinate) (positive : 0 < target) (resolution : Accuracy.Resolution data 1 target)
    (resolutionEq : resolution = Accuracy.resolve safe 1 (by decide) target positive) (payload : Payload)
    (outside : Payload → RefinementQuestion parentDepth parents resolution →
      RefinementReply parentDepth parents resolution) :
    let computation := refine parentDepth parents parentWidths target positive resolution resolutionEq
    let oracle := refineAnswer parentDepth parents resolution
    computation.run (Boundary.Trace.overlay (computation.run oracle).trace (outside payload)) =
      computation.run oracle :=
  Protocol.annotation_erasure (refine parentDepth parents parentWidths target positive resolution resolutionEq)
    (refineAnswer parentDepth parents resolution) payload outside

end Observation

end Purelib.Integration.Algebraic.SquareFactor.UniformRefinement
