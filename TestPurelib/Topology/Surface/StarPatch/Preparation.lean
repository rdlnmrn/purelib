module
-- Kernel decisions reduce the original private worker of the retained take values.
import all Init.Data.List.Impl

public import TestPurelib.Topology.Surface.StarPatch
public import Purelib.Topology.Surface.Triangulation.StarPatch.Preparation

/-!
# Actual original cube arc-preparation outcomes

The original proper-arc regions are requested by positions alone. Checked
success constructs their actual ordered boundaries and schedules; failed
requests retain their original selected cells, faces and requested bounds.
-/

public section

namespace TestPurelib.Topology.Surface.StarPatch.Preparation

open Purelib.Topology.Surface.Triangulation.StarPatch
open Purelib.Topology.Surface.Word

/-- Request the same actual two-cell attachment of original cube vertex three using only its original positions. -/
@[expose] def request : ArcRequest 8 := ⟨3, 5, 2, 1, 2⟩

/-- Retain the complete typed original preparation outcome for this finite request. -/
@[expose] def outcome := prepareArc Cube.surface [2, 0] ArcRegions.two.1 request

/-- The original bounded request is accepted by the actual executable checker. -/
theorem accepted : outcome.toOption.isSome := by decide

/-- Read the exact stored successful original request certificate, without recomputing either cut. -/
@[expose] def prepared := outcome.toOption.get accepted

/-- Construct the original geometric three-star patch from the actual retained preparation certificate. -/
@[expose] def three := prepared.patch ArcRegions.two.2

/-- Automatic preparation computes the same actual ordered original frontier as the checked proper-arc fixture. -/
theorem boundary : three.1 = ArcRegions.three.1 := by decide

/-- The actual prepared contraction derives its three original positive vertex occurrences. -/
theorem occurrences : three.2.schedule.occurrences = [(3, false), (2, false), (0, false)] :=
  prepared.patch_occurrences ArcRegions.two.2

/-- Both complete old and new cut certificates are those computed at their original requested word positions. -/
example : prepared.cuts.oldCut = Selection.WordBlock.cut ArcRegions.two.1 request.oldOffset request.sharedLength :=
  prepared.cuts.old_eq

/-- The too-long original old-frontier request retains the precise original bound violation. -/
example : (match prepareArc Cube.surface [2, 0] ArcRegions.two.1 ⟨3, 20, 2, 1, 2⟩ with
    | .error (.oldBound _) => true
    | _ => false) = true := by decide

/-- An original repeated vertex request retains the actual original-region membership diagnostic. -/
example : (match prepareArc Cube.surface [2, 0] ArcRegions.two.1 ⟨0, 5, 2, 1, 2⟩ with
    | .error (.repeated _) => true
    | _ => false) = true := by decide

/-- An empty shared-block request retains its actual completed old/new cuts and empty-original-block evidence. -/
example : (match prepareArc Cube.surface [2, 0] ArcRegions.two.1 ⟨3, 5, 0, 1, 2⟩ with
    | .error (.sharedEmpty _ _) => true
    | _ => false) = true := by decide

/-- A mismatched actual original new-star cut retains its exact orientation failure and both cut caches. -/
example : (match prepareArc Cube.surface [2, 0] ArcRegions.two.1 ⟨3, 5, 2, 0, 2⟩ with
    | .error (.orientation _ _) => true
    | _ => false) = true := by decide

/-- A proper one-cell request cannot hide its additional actual original vertex-three cell contact. -/
example : (match prepareArc Cube.surface [2, 0] ArcRegions.two.1 ⟨3, 6, 1, 0, 3⟩ with
    | .error (.cells _ index reversed _) => some (index, reversed)
    | _ => none) = some (⟨1, by decide⟩, true) := by decide

/-- The face scanner identifies actual original face seven as the extra contact outside a one-cell request. -/
example : (match checkFaces Cube.surface [2, 0] 3 [⟨⟨2, by decide⟩, false⟩] with
    | .inl ⟨face, _, _, _⟩ => some face
    | .inr _ => none) = some 7 := by decide

/-- The finite request bank retains attempted invalid positions and the genuine proper-arc request in that order. -/
@[expose] def requests : List (ArcRequest 8) := [⟨3, 20, 2, 1, 2⟩, ⟨3, 6, 1, 0, 3⟩, request]

/-- Prepare each original submitted candidate once and retain its complete typed result alongside it. -/
@[expose] def outcomes := prepareArcs Cube.surface [2, 0] ArcRegions.two.1 requests

/-- Candidate replay retains every original request, including failed attempts, in its exact original order. -/
theorem requests_readback : outcomes.map (fun entry => entry.1) = requests :=
  prepareArcs_requests Cube.surface [2, 0] ArcRegions.two.1 requests

end TestPurelib.Topology.Surface.StarPatch.Preparation
