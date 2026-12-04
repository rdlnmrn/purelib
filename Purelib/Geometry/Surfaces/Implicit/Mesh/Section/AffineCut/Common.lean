module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Seam
public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Stage
public import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Triangle
import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Automatic

/-! # Repair only the planes of failed common-partition triangle tests

Each stage is inspected against the same two original partitions.
Only the precise reported boundary or tetrahedron facet is cut.
A bounded run retains every accepted subdivision and the full terminal
triangle inspection, including any actual unresolved child.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Geometry.Space.Box.Partition.CommonRefinement (TriangleInspection)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (axisNormal triangleBarycenter)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Surfaces.Triangulation
open AffineCut (Stage OnSide faceCorners)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Polygon

variable {box : Box} {first last : box.Partition}
  {vertices faces : Nat} {source : Stokes.Triangulation vertices faces}
  {sourcePoints : Fin vertices → Vector3 Rational}

/-- Read the actual spatial corners of a current source occurrence. -/
@[expose] public def corners (stage : Stage source sourcePoints) (child : Fin stage.faceCount) :
    Fin 3 → Fin 3 → Rational :=
  fun slot => spatialCoordinate (faceCorners stage.owner stage.point child slot)

/-- The actual common leaf selected by the original barycenter locator. -/
public abbrev CenterLeaf (shared : CommonRefinement first last) (points : Fin 3 → Fin 3 → Rational) :=
  { leaf : Fin shared.partition.leaves.length //
    (shared.partition.leaves.get leaf).Contains (triangleBarycenter points) }

set_option genInjectivity false in
/-- Which original boundary or tetrahedron facet of a single common leaf can require a cut. -/
public inductive PlaneLocation where
  /-- The lower or upper bound of this common leaf along the actual axis. -/
  | boundary (axis : Fin 3) (high : Bool)
  /-- The indicated facet of an original tetrahedron of this leaf's first parent. -/
  | firstFacet (tetrahedron : Fin 6) (slot : Fin 4)
  /-- The indicated facet of an original tetrahedron of this leaf's last parent. -/
  | lastFacet (tetrahedron : Fin 6) (slot : Fin 4)

/-- Retain the selected original common leaf and the indexed location of its repair plane. -/
public abbrev PlaneSource (shared : CommonRefinement first last) :=
  Fin shared.partition.leaves.length × PlaneLocation

/-- Read its exact plane coefficients from the retained common leaf and its actual parent maps. -/
@[expose] public def PlaneSource.plane (shared : CommonRefinement first last)
    (source : PlaneSource shared) : Plane3 Rational :=
  match source.2 with
  | .boundary axis high =>
    let range := (shared.partition.leaves.get source.1).axis axis
    ⟨axisNormal axis, -(if high then range.upper else range.lower)⟩
  | .firstFacet tetrahedron slot =>
    (first.leaves.get (shared.firstParents source.1).val).tetrahedronWeightPlane tetrahedron slot
  | .lastFacet tetrahedron slot =>
    (last.leaves.get (shared.lastParents source.1).val).tetrahedronWeightPlane tetrahedron slot

set_option genInjectivity false in
/-- Inspect a current triangle against the original root and its two common leaf parents. -/
public inductive ChildCheck (shared : CommonRefinement first last) (points : Fin 3 → Fin 3 → Rational) where
  /-- One actual corner is outside the root of the requested common refinement. -/
  | outsideRoot (slot : Fin 3) (failed : ¬ box.Contains (points slot))
  /-- The exact common-partition inspection and its actual barycenter leaf. -/
  | inspected (leaf : CenterLeaf shared points) (result : TriangleInspection shared leaf.val points)

/-- Decide the three original root memberships before calling the exact common locator. -/
public def inspectChild (shared : CommonRefinement first last) (proper : box.Proper)
    (points : Fin 3 → Fin 3 → Rational) : ChildCheck shared points := by
  let fits := fun slot : Fin 3 => box.Contains (points slot)
  letI decider : DecidablePred fits := fun slot => by
    unfold fits Box.Contains Purelib.Data.Rat.Interval.Bounds.Contains
    infer_instance
  match Check.check fits with
  | .invalid slot failed => exact .outsideRoot slot failed
  | .valid inside =>
    let located := shared.inspectTriangle proper proper points inside
    exact .inspected located.1 located.2

namespace ChildCheck

variable {shared : CommonRefinement first last} {points : Fin 3 → Fin 3 → Rational}

/-- The actual inspection located both original tetrahedra. -/
@[expose] public def Located : ChildCheck shared points → Prop
  | .inspected _ (.located _ _) => True
  | _ => False

/-- The location test reads the retained result tag without repeating any geometry. -/
public instance (child : ChildCheck shared points) : Decidable child.Located := by
  cases child with
  | outsideRoot _ _ => exact isFalse id
  | inspected _ result => cases result <;> unfold Located <;> infer_instance

/-- Select the original source of the failed leaf bound or original facet of the current triangle.

A bad common-box coordinate retains the violated lower or upper bound
of that same bounded leaf. Tetrahedron repairs retain the same parent
side and facet indices held by the inspected result.
-/
@[expose] public def repairSource : ChildCheck shared points → Option (PlaneSource shared)
  | .outsideRoot _ _ => none
  | .inspected leaf (.outside corner axis _) =>
    let range := (shared.partition.leaves.get leaf.val).axis axis
    some (leaf.val, .boundary axis (if points corner axis < range.lower then false else true))
  | .inspected leaf (.firstFacet tetrahedron slot _) => some (leaf.val, .firstFacet tetrahedron slot)
  | .inspected leaf (.lastFacet tetrahedron slot _) => some (leaf.val, .lastFacet tetrahedron slot)
  | .inspected _ (.located _ _) => none

/-- Read the actual cutting plane of the same original reported repair source. -/
public def repairPlane (saved : ChildCheck shared points) : Option (Plane3 Rational) :=
  saved.repairSource.map (PlaneSource.plane shared)

/-- Absence of an actual repair is exactly absence of an original repair source. -/
public theorem repairPlane_eq_none (saved : ChildCheck shared points) :
    saved.repairPlane = none ↔ saved.repairSource = none := by
  unfold repairPlane
  cases saved.repairSource with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some _ =>
    constructor
    · intro absent
      cases absent
    · intro absent
      cases absent

/-- The reported repair is the exact plane of the selected indexed original source. -/
public theorem repairPlane_origin (saved : ChildCheck shared points) {plane : Plane3 Rational}
    (reads : saved.repairPlane = some plane) :
    ∃ source, saved.repairSource = some source ∧ PlaneSource.plane shared source = plane := by
  unfold repairPlane at reads
  match selected : saved.repairSource with
  | none =>
    rw [selected] at reads
    cases reads
  | some source =>
    rw [selected] at reads
    exact ⟨source, rfl, Option.some.inj reads⟩

/-- Read both certified original tetrahedral locations from the exact successful result. -/
public def locations (saved : ChildCheck shared points) (located : saved.Located) :
    (leaf : CenterLeaf shared points) ×
      (Box.Partition.Tetrahedra.TriangleLocation first (shared.firstParents leaf.val).val points ×
        Box.Partition.Tetrahedra.TriangleLocation last (shared.lastParents leaf.val).val points) := by
  cases saved with
  | outsideRoot _ _ => exact False.elim located
  | inspected leaf check =>
    cases check with
    | outside _ _ _ => exact False.elim located
    | firstFacet _ _ _ => exact False.elim located
    | lastFacet _ _ _ => exact False.elim located
    | located left right => exact ⟨leaf, left, right⟩

end ChildCheck

/-- Materialized checks of every actual child in original occurrence order. -/
public abbrev Survey (shared : CommonRefinement first last) (stage : Stage source sourcePoints) :=
  DependentVector (fun child : Fin stage.faceCount => ChildCheck shared (corners stage child))

/-- Inspect the exact current affine triangles against the same original pair of partitions. -/
public def inspect (shared : CommonRefinement first last) (proper : box.Proper)
    (stage : Stage source sourcePoints) : Survey shared stage :=
  DependentVector.ofFn (fun child => inspectChild shared proper (corners stage child))

set_option genInjectivity false in
/-- One actual failed child and its exact selected cutting plane. -/
public structure Offender {shared : CommonRefinement first last} {stage : Stage source sourcePoints}
    (survey : Survey shared stage) where
  /-- The first checked child that failed the location test. -/
  child : Fin stage.faceCount
  /-- The exact geometry of that original boundary or tetrahedron facet. -/
  plane : Plane3 Rational
  /-- The plane reads the retained failed test of the same bounded child. -/
  reads : (survey.get child).repairPlane = some plane
  /-- The current triangle actually cuts across this plane. -/
  straddles : ¬ OnSide plane (faceCorners stage.owner stage.point child)

/-- A repair cannot request any plane already paid by the current retained geometry. -/
public theorem Offender.fresh {shared : CommonRefinement first last} {stage : Stage source sourcePoints}
    {survey : Survey shared stage} (saved : Offender survey) : saved.plane ∉ stage.planes :=
  fun earlier => saved.straddles (stage.sides saved.plane earlier saved.child)

set_option genInjectivity false in
/-- Locate all children, retain the first unrepairable child, or pick its exact offending plane. -/
public inductive Selection {shared : CommonRefinement first last} {stage : Stage source sourcePoints}
    (survey : Survey shared stage) where
  /-- Each actual child keeps the two tetrahedra of its original leaf parents. -/
  | complete (all : ∀ child, (survey.get child).Located)
  /-- The first unlocated child requests no repair plane. -/
  | outsideRoot (child : Fin stage.faceCount) (missing : ¬ (survey.get child).Located)
      (noRepair : (survey.get child).repairPlane = none)
  /-- The diagnosed plane did not cut the actual child, so this attempt makes no subdivision. -/
  | oneSide (child : Fin stage.faceCount) (plane : Plane3 Rational)
      (reads : (survey.get child).repairPlane = some plane)
      (side : OnSide plane (faceCorners stage.owner stage.point child))
  /-- The exact reported plane cuts the first unlocated child. -/
  | cut (saved : Offender survey)

/-- Select one repair from the exact retained inspection of the first unlocated child. -/
public def select {shared : CommonRefinement first last} {stage : Stage source sourcePoints}
    (survey : Survey shared stage) : Selection survey := by
  match Check.check (fun child => (survey.get child).Located) with
  | .valid all => exact .complete all
  | .invalid child missing =>
    match read : (survey.get child).repairPlane with
    | none => exact .outsideRoot child missing read
    | some plane =>
      if side : OnSide plane (faceCorners stage.owner stage.point child) then
        exact .oneSide child plane read side
      else
        exact .cut ⟨child, plane, read, side⟩

set_option genInjectivity false in
/-- A terminal inspection with the exact reason no further cutting occurred. -/
public inductive Terminal {shared : CommonRefinement first last} {stage : Stage source sourcePoints}
    (survey : Survey shared stage) (fuel : Nat) where
  /-- Every actual triangle has been located in both original partitions. -/
  | complete (all : ∀ child, (survey.get child).Located)
  /-- The first unlocated child had no available boundary or facet repair. -/
  | outsideRoot (child : Fin stage.faceCount) (missing : ¬ (survey.get child).Located)
      (noRepair : (survey.get child).repairPlane = none)
  /-- The reported plane did not cut the identified actual child. -/
  | oneSide (child : Fin stage.faceCount) (plane : Plane3 Rational)
      (reads : (survey.get child).repairPlane = some plane)
      (side : OnSide plane (faceCorners stage.owner stage.point child))
  /-- The identified repair remains with its exact failing triangle and exhausted budget. -/
  | exhausted (none : fuel = 0) (saved : Offender survey)
  /-- The actual attempted step retained a child that still straddles its requested plane. -/
  | straddles (saved : Offender survey) (step : Stage.Step stage saved.plane)
      (child : Fin step.run.triangulation.2.1)
      (failure : ¬ OnSide saved.plane (faceCorners step.run.triangulation.2.2 step.run.point child))
  /-- The actual attempted step retained a child with a failed original-coordinate test. -/
  | coordinates (saved : Offender survey) (step : Stage.Step stage saved.plane)
      (child : Fin step.run.triangulation.2.1) (failure : ¬ (step.inspection.coordinates.get child).Ready)

set_option genInjectivity false in
/-- A bounded repair trace retaining each exact accepted step and full terminal inspection. -/
public inductive Sweep (shared : CommonRefinement first last) :
    Stage source sourcePoints → Nat → Type 2 where
  /-- The actual endpoint and its terminal geometric tests. -/
  | terminal {stage fuel} (survey : Survey shared stage) (reason : Terminal survey fuel) :
    Sweep shared stage fuel
  /-- The original failure, actual accepted cut, and next retained ancestry. -/
  | advanced {stage fuel} (survey : Survey shared stage) (selected : Offender survey)
      (step : Stage.Step stage selected.plane) (ready : step.inspection.Accepted)
      (after : Stage source sourcePoints) (reads : after = step.accept ready)
      (tail : Sweep shared after fuel) : Sweep shared stage (fuel + 1)

/-- Sweep up to the given number of actual offending planes, retaining every failure and accepted step. -/
public def sweep (shared : CommonRefinement first last) (proper : box.Proper) :
    (fuel : Nat) → (stage : Stage source sourcePoints) → Sweep shared stage fuel
  | budget, stage =>
    let survey := inspect shared proper stage
    match select survey with
    | .complete all => .terminal survey (.complete all)
    | .outsideRoot child missing noRepair => .terminal survey (.outsideRoot child missing noRepair)
    | .oneSide child plane reads side => .terminal survey (.oneSide child plane reads side)
    | .cut selected =>
      match budget with
      | 0 => .terminal survey (.exhausted rfl selected)
      | fuel + 1 =>
        let step := stage.cut selected.plane
        match step.inspection.outcome with
        | .straddles child failed => .terminal survey (.straddles selected step child failed)
        | .coordinates child failed => .terminal survey (.coordinates selected step child failed)
        | .accepted ready =>
          let after := step.accept ready
          .advanced survey selected step ready after rfl (sweep shared proper fuel after)
termination_by structural fuel _ => fuel

/-- The sweep reads one exact survey and continues only after an accepted requested cut. -/
public theorem sweep_step (shared : CommonRefinement first last) (proper : box.Proper)
    (fuel : Nat) (stage : Stage source sourcePoints) :
    sweep shared proper fuel stage =
      let survey := inspect shared proper stage
      match select survey with
      | .complete all => .terminal survey (.complete all)
      | .outsideRoot child missing noRepair => .terminal survey (.outsideRoot child missing noRepair)
      | .oneSide child plane reads side => .terminal survey (.oneSide child plane reads side)
      | .cut selected =>
        match fuel with
        | 0 => .terminal survey (.exhausted rfl selected)
        | remaining + 1 =>
          let step := stage.cut selected.plane
          match step.inspection.outcome with
          | .straddles child failed => .terminal survey (.straddles selected step child failed)
          | .coordinates child failed => .terminal survey (.coordinates selected step child failed)
          | .accepted ready =>
            let after := step.accept ready
            .advanced survey selected step ready after rfl (sweep shared proper remaining after) := by
  cases fuel <;> rw [sweep] <;> cases select (inspect shared proper stage) <;> rfl

namespace Sweep

/-- Read the exact terminal stage, remaining budget, and its retained geometric results. -/
public def result {shared : CommonRefinement first last} :
    (stage : Stage source sourcePoints) → {fuel : Nat} → Sweep shared stage fuel →
      (endpoint : Stage source sourcePoints) × (remaining : Nat) ×
        (survey : Survey shared endpoint) × Terminal survey remaining
  | stage, fuel, .terminal survey reason => ⟨stage, fuel, survey, reason⟩
  | _, _, .advanced _ _ _ _ after _ tail => result after tail

/-- A terminal trace reads the same stage, fuel, and inspection. -/
public theorem result_terminal {shared : CommonRefinement first last} {stage : Stage source sourcePoints}
    {fuel : Nat} (survey : Survey shared stage) (reason : Terminal survey fuel) :
    result stage (.terminal survey reason) = ⟨stage, fuel, survey, reason⟩ := (rfl)

/-- An advanced trace reads the exact terminal result of its retained tail. -/
public theorem result_advanced {shared : CommonRefinement first last} {stage : Stage source sourcePoints}
    {fuel : Nat} (survey : Survey shared stage) (selected : Offender survey)
    (step : Stage.Step stage selected.plane) (ready : step.inspection.Accepted)
    (after : Stage source sourcePoints) (reads : after = step.accept ready) (tail : Sweep shared after fuel) :
    result stage (.advanced survey selected step ready after reads tail) = result after tail := (rfl)

end Sweep
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Data.Rat.Fraction (Rational)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}

/-- Perform a bounded common-cut sweep from one original checked implicit section mesh. -/
public def refineCommonCut (mesh : SectionMesh proposal) (target : box.Partition) (fuel : Nat) :
    (shared : CommonRefinement input.partition target) ×
      (start : AffineCut.Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal)) ×
        CommonCut.Sweep shared start fuel :=
  let shared := input.partition.common target
  let start := AffineCut.Stage.start mesh.manifold.incidence (AffineFaceCut.oldPosition prepared proposal)
  ⟨shared, start, CommonCut.sweep shared prepared.proper fuel start⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
