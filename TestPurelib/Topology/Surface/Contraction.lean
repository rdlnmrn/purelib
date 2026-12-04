module

import TestPurelib.Topology.Surface.Cube
import Purelib.Topology.Surface.Triangulation.Contraction.Adjacent
import Purelib.Data.List.Membership

/-! # Actual original cube adjacent-star contractions -/

namespace TestPurelib.Topology.Surface.Contraction

open Purelib.Topology.Surface.Triangulation (Contraction)
open Purelib.Topology.Surface.Triangulation.Contraction

/-- Every original cube link used by any retained shared-cell occurrence is closed. -/
private theorem closed : ∀ vertex : Fin 8, (Cube.orders vertex).closed = true := by decide

/-- Every original cube internal cell computes an actual outer boundary and its two-star cellular contraction. -/
private def adjacent (cell : Fin Cube.owner.internalEdges.length) :=
  Adjacent.schedule Cube.surface cell (closed _) (closed _)

/-- Each computed cube boundary crosses precisely the two original endpoint vertices of its shared original cell. -/
private theorem adjacent_occurrences (cell : Fin Cube.owner.internalEdges.length) :
    (adjacent cell).occurrences =
      [((Cube.surface.incidence.corner (.interior cell false)).vertex, false),
        ((Cube.surface.incidence.corner (.interior cell true)).vertex, false)] :=
  Adjacent.schedule_occurrences Cube.surface cell (closed _) (closed _)

/-- The first actual shared cube cell joins the original vertices zero and two. -/
private theorem first_occurrences : (adjacent ⟨0, by decide⟩).occurrences = [(0, false), (2, false)] :=
  (adjacent_occurrences ⟨0, by decide⟩).trans (by decide)

/-- The two original endpoint stars meet in exactly the two actual incident faces of the first shared cell. -/
private theorem first_intersection : ∀ face : Fin 12,
    (face ∈ (Cube.orders 0).corners.map (fun corner => corner.face) ∧
      face ∈ (Cube.orders 2).corners.map (fun corner => corner.face)) ↔ face = 0 ∨ face = 9 := by
  let first := (Cube.orders 0).corners.map (fun corner => corner.face)
  let last := (Cube.orders 2).corners.map (fun corner => corner.face)
  let membership (face : Fin 12) (faces : List (Fin 12)) :=
    @Purelib.Data.List.Membership.decideEq _ (instDecidableEqFin 12) face faces
  let decisions (face : Fin 12) : Decidable ((face ∈ first ∧ face ∈ last) ↔ face = 0 ∨ face = 9) := by
    let _ := membership face first
    let _ := membership face last
    let _ := instDecidableEqFin 12 face 0
    let _ := instDecidableEqFin 12 face 9
    infer_instance
  exact @of_decide_eq_true _ (@Nat.decidableForallFin 12 _ decisions) rfl

end TestPurelib.Topology.Surface.Contraction
