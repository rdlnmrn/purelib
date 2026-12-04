module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryBoundary
import Purelib.Data.List.Membership

/-! # Protected edges in retained recovery iterations

Every removed diagonal strictly crosses the original target. A coordinate edge
with a genuine strict-crossing exclusion therefore survives the removal list in
both orientations, regardless of the terminal result.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A non-crossing directed edge and its reverse are absent from the actual removal list.

The exclusion concerns strict crossings with the original target, and the list
contains the selected old diagonal from every clear and recovered step. It
does not exclude the edge from the replacement list.
-/
theorem RecoveryIteration.protected_not_removed {original : CoordinateTriangle}
    {first last : Canonical} {faces : List CoordinateTriangle}
    {previous : Refinement original faces}
    (run : RecoveryIteration original first last faces previous) (a b : Canonical)
    (clear : ¬ StrictEdgeCrossing first last a b) :
    (a, b) ∉ run.removedEdges ∧ (b, a) ∉ run.removedEdges := by
  have reverseClear : ¬ StrictEdgeCrossing first last b a := by
    intro crossing
    obtain ⟨value, strict⟩ := crossing
    exact clear ⟨value.reverseSecond, value.reverseSecond_strict strict⟩
  induction run with
  | zero previous count => exact ⟨fun member => List.not_mem_nil member, fun member => List.not_mem_nil member⟩
  | exhausted previous attempts originals unready =>
    exact ⟨fun member => List.not_mem_nil member, fun member => List.not_mem_nil member⟩
  | recovered previous selection oldReady same decision =>
    have crossing := selection.selected.candidate.checked.strictCrossing oldReady
    have reversed : StrictEdgeCrossing first last selection.selected.candidate.last
        selection.selected.candidate.first := by
      obtain ⟨value, strict⟩ := crossing
      exact ⟨value.reverseSecond, value.reverseSecond_strict strict⟩
    constructor <;> intro member
    · rcases Membership.mem_cons.mp member with eq | member
      · cases eq
        exact clear reversed
      · rcases Membership.mem_cons.mp member with eq | member
        · cases eq
          exact clear crossing
        · exact List.not_mem_nil member
    · rcases Membership.mem_cons.mp member with eq | member
      · cases eq
        exact reverseClear reversed
      · rcases Membership.mem_cons.mp member with eq | member
        · cases eq
          exact reverseClear crossing
        · exact List.not_mem_nil member
  | clear previous selection oldReady reject decision next ih =>
    have crossing := selection.selected.candidate.checked.strictCrossing oldReady
    have reversed : StrictEdgeCrossing first last selection.selected.candidate.last
        selection.selected.candidate.first := by
      obtain ⟨value, strict⟩ := crossing
      exact ⟨value.reverseSecond, value.reverseSecond_strict strict⟩
    constructor <;> intro member
    · rcases Membership.mem_cons.mp member with eq | member
      · cases eq
        exact clear reversed
      · rcases Membership.mem_cons.mp member with eq | member
        · cases eq
          exact clear crossing
        · exact ih.1 member
    · rcases Membership.mem_cons.mp member with eq | member
      · cases eq
        exact reverseClear reversed
      · rcases Membership.mem_cons.mp member with eq | member
        · cases eq
          exact reverseClear crossing
        · exact ih.2 member

end Purelib.Geometry.Triangles.BoxRefinement
