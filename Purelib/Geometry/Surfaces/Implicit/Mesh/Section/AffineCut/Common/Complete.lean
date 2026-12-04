module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Common.Budget
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Common.Failures
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Common.Initial
import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Sweep.Geometry

/-! # Complete the actual common-cut sweep with computed finite fuel -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source} {target : box.Partition}
  {shared : CommonRefinement input.partition target}

/-- At a regular covered mesh endpoint only completion or exhausting the supplied fuel remains. -/
private def Terminal.onlyFuel {mesh : SectionMesh proposal}
    {stage : Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal)}
    {survey : Survey shared stage} {fuel : Nat} : Terminal survey fuel → Prop
  | .complete _ | .exhausted _ _ => True
  | _ => False

/-- The actual sweep preserves regularity at every accepted step and rules out geometric rejection. -/
private theorem sweep_geometry (mesh : SectionMesh proposal) (fuel : Nat)
    (stage : Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal))
    (regular : RegularFaces stage.owner stage.point) :
    (Sweep.result stage (sweep shared prepared.proper fuel stage)).2.2.2.onlyFuel := by
  induction fuel generalizing stage with
  | zero =>
    rw [sweep_step]
    dsimp only
    cases select (inspect shared prepared.proper stage) with
    | complete all =>
      rw [Sweep.result_terminal]
      exact True.intro
    | outsideRoot child missing noRepair =>
      obtain ⟨plane, received, _⟩ := mesh_child_needsRepair mesh stage (inspect shared prepared.proper stage)
        child missing
      have contradiction := noRepair.symm.trans received
      cases contradiction
    | oneSide child plane reads side =>
      exact (((inspect shared prepared.proper stage).get child).repairPlane_straddles reads side).elim
    | cut selected =>
      rw [Sweep.result_terminal]
      exact True.intro
  | succ remaining continued =>
    rw [sweep_step]
    dsimp only
    cases select (inspect shared prepared.proper stage) with
    | complete all =>
      rw [Sweep.result_terminal]
      exact True.intro
    | outsideRoot child missing noRepair =>
      obtain ⟨plane, received, _⟩ := mesh_child_needsRepair mesh stage (inspect shared prepared.proper stage)
        child missing
      have contradiction := noRepair.symm.trans received
      cases contradiction
    | oneSide child plane reads side =>
      exact (((inspect shared prepared.proper stage).get child).repairPlane_straddles reads side).elim
    | cut selected =>
      have closed := stage.boundary_eq.trans mesh.closed
      obtain ⟨accepted, actual⟩ := stage.cut_accepted selected.plane closed regular
      dsimp only
      rw [actual]
      dsimp only
      rw [Sweep.result_advanced]
      exact continued _ (stage.accept_cut_regular selected.plane regular accepted)

/-- A terminal result with neither a geometric failure nor exhaustion has every original location. -/
private theorem Terminal.allLocated {mesh : SectionMesh proposal}
    {stage : Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal)}
    {survey : Survey shared stage} {fuel : Nat} (reason : Terminal survey fuel)
    (geometry : reason.onlyFuel) (enough : ¬ reason.Exhausted) : ∀ child, (survey.get child).Located := by
  cases reason with
  | complete all => exact all
  | exhausted _ _ => exact (enough True.intro).elim
  | outsideRoot _ _ _ | oneSide _ _ _ _ | straddles _ _ _ _ | coordinates _ _ _ _ => exact geometry.elim

/-- With the computed budget the actual sweep from the original mesh locates every terminal child. -/
private theorem sweep_allLocated (mesh : SectionMesh proposal) :
    let points := AffineFaceCut.oldPosition prepared proposal
    let start := Stage.start mesh.manifold.incidence points
    let trace := sweep shared prepared.proper (sufficientFuel shared) start
    let final := Sweep.result start trace
    ∀ child, (final.2.2.1.get child).Located := by
  let points := AffineFaceCut.oldPosition prepared proposal
  let start := Stage.start mesh.manifold.incidence points
  let trace := sweep shared prepared.proper (sufficientFuel shared) start
  let final := Sweep.result start trace
  have regular := Stage.start_regular mesh.manifold.incidence points (originalFace_normal_ne_zero mesh)
  exact final.2.2.2.allLocated (sweep_geometry mesh (sufficientFuel shared) start regular)
    (trace.sufficientFuel_not_exhausted (Stage.start_planes mesh.manifold.incidence points))

/-- The complete retained common cut of one original closed mesh over both ambient partitions. -/
public abbrev Completed (mesh : SectionMesh proposal) (target : box.Partition) :=
    (shared : CommonRefinement input.partition target) ×
      (start : Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal)) ×
      { trace : Sweep shared start (sufficientFuel shared) //
        let final := Sweep.result start trace
        ∀ child, (final.2.2.1.get child).Located }

/-- Refine the actual checked closed mesh along both partitions with no submitted fuel or geometry premise.

The result retains the same chronological sweep, original face weights,
and final per-child survey as the bounded interface. Every terminal
triangle is located in an original tetrahedron of each partition.
-/
public def complete (mesh : SectionMesh proposal) (target : box.Partition) : Completed mesh target :=
  let shared := input.partition.common target
  let start := Stage.start mesh.manifold.incidence (AffineFaceCut.oldPosition prepared proposal)
  let trace := sweep shared prepared.proper (sufficientFuel shared) start
  ⟨shared, start, ⟨trace, sweep_allLocated (shared := shared) mesh⟩⟩

/-- The actual completed source stage has no repeated cut plane. -/
public theorem complete_final_unique (mesh : SectionMesh proposal) (target : box.Partition) :
    let saved := complete mesh target
    (saved.2.2.val.result saved.2.1).1.planes.Nodup := by
  let saved := complete mesh target
  have empty : saved.2.1.planes = [] :=
    Stage.start_planes mesh.manifold.incidence (AffineFaceCut.oldPosition prepared proposal)
  have unique : saved.2.1.planes.Nodup := empty.symm ▸ List.Pairwise.nil
  have admitted : ∀ plane, plane ∈ saved.2.1.planes → plane ∈ candidatePlanes saved.1 := by
    intro plane observed
    rw [empty] at observed
    nomatch observed
  exact (saved.2.2.val.history unique admitted).1

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut
