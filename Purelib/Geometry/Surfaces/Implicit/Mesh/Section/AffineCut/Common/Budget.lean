module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Common
import Purelib.Data.List.Deduplicate
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! # Finite budget of exact original planes for a common-cut sweep -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut

open Purelib.Data.List
open Purelib.Data.List.OfFn
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Surfaces.Triangulation
open AffineCut (Stage)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Polygon

variable {box : Box} {first last : box.Partition}
  {vertices faces : Nat} {source : Stokes.Triangulation vertices faces}
  {sourcePoints : Fin vertices → Vector3 Rational}

/-- Enumerate the four original facets of each of the six tetrahedra of a parent. -/
private def parentFacets (read : Fin 6 → Fin 4 → PlaneLocation) : List PlaneLocation :=
  (List.ofFn (fun index : Fin 6 => index)).flatMap (fun index => List.ofFn (read index))

/-- Every original facet of the parent has its occurrence in the same displayed enumeration. -/
private theorem mem_parentFacets (read : Fin 6 → Fin 4 → PlaneLocation) (tetrahedron : Fin 6) (slot : Fin 4) :
    read tetrahedron slot ∈ parentFacets read :=
  Flatten.mem_flatMap.mpr ⟨tetrahedron, Basic.mem_ofFn.mpr ⟨tetrahedron, rfl⟩,
    Basic.mem_ofFn.mpr ⟨slot, rfl⟩⟩

/-- Each common leaf contributes its six boundaries and both original parents' 24 facets. -/
private def leafLocations : List PlaneLocation :=
  ((List.ofFn (fun axis : Fin 3 => axis)).flatMap
    (fun axis => [.boundary axis false, .boundary axis true])) ++
    (parentFacets .firstFacet ++ parentFacets .lastFacet)

/-- Each possible local repair source occurs in the declared original index order. -/
private theorem mem_leafLocations (location : PlaneLocation) : location ∈ leafLocations := by
  cases location with
  | boundary axis high =>
    apply Membership.mem_append.mpr
    apply Or.inl
    refine Flatten.mem_flatMap.mpr ⟨axis, Basic.mem_ofFn.mpr ⟨axis, rfl⟩, ?_⟩
    cases high
    · exact List.Mem.head _
    · exact List.Mem.tail _ (List.Mem.head _)
  | firstFacet tetrahedron slot =>
    exact Membership.mem_append.mpr (.inr (Membership.mem_append.mpr
      (.inl (mem_parentFacets .firstFacet tetrahedron slot))))
  | lastFacet tetrahedron slot =>
    exact Membership.mem_append.mpr (.inr (Membership.mem_append.mpr
      (.inr (mem_parentFacets .lastFacet tetrahedron slot))))

/-- Enumerate original common leaves, then their indexed boundary and original-parent facet occurrences.

Repeated planes from different owners retain both distinct occurrences in this source list.
-/
public def candidateSources (shared : CommonRefinement first last) : List (PlaneSource shared) :=
  (List.ofFn (fun leaf : Fin shared.partition.leaves.length => leaf)).flatMap
    (fun leaf => leafLocations.map (fun location => (leaf, location)))

/-- Every original repair source occurs in the indexed finite inventory. -/
public theorem source_mem_candidates (shared : CommonRefinement first last) (whereFrom : PlaneSource shared) :
    whereFrom ∈ candidateSources shared :=
  Flatten.mem_flatMap.mpr ⟨whereFrom.1, Basic.mem_ofFn.mpr ⟨whereFrom.1, rfl⟩,
    Map.mem_map.mpr ⟨whereFrom.2, mem_leafLocations whereFrom.2, rfl⟩⟩

/-- Materialize the exact plane of each original occurrence, in the same order. -/
public def candidatePlanes (shared : CommonRefinement first last) : List (Plane3 Rational) :=
  (candidateSources shared).map (PlaneSource.plane shared)

/-- The sufficient fuel counts all original occurrences, with 54 planes per common leaf. -/
public def sufficientFuel (shared : CommonRefinement first last) : Nat := shared.partition.leaves.length * 54

/-- The indexed source inventory has 54 original occurrences for each common leaf. -/
public theorem candidateSources_length (shared : CommonRefinement first last) :
    (candidateSources shared).length = sufficientFuel shared := by
  unfold candidateSources sufficientFuel
  rw [Flatten.length_flatMap_map, Basic.length_ofFn]
  have localCount : leafLocations.length = 54 := by decide +kernel
  rw [localCount]

/-- The plane inventory retains the same count, including repeated coefficients. -/
public theorem candidatePlanes_length (shared : CommonRefinement first last) :
    (candidatePlanes shared).length = sufficientFuel shared :=
  (Map.length_map _ _).trans (candidateSources_length shared)

/-- The actual diagnostic plane of an original retained child failure belongs to the original inventory. -/
public theorem Offender.mem_candidates {shared : CommonRefinement first last} {stage : Stage source sourcePoints}
    {survey : Survey shared stage} (saved : Offender survey) : saved.plane ∈ candidatePlanes shared := by
  obtain ⟨whereFrom, _, read⟩ := (survey.get saved.child).repairPlane_origin saved.reads
  exact Map.mem_map.mpr ⟨whereFrom, source_mem_candidates shared whereFrom, read⟩

/-- Plane equality compares the exact stored normal and constant. -/
private def planeEquality (first last : Plane3 Rational) : Decidable (first = last) := by
  if sameNormal : first.normal = last.normal then
    if sameConstant : first.constant = last.constant then
      exact isTrue (by cases first; cases last; cases sameNormal; cases sameConstant; rfl)
    else
      exact isFalse (fun same => sameConstant (congrArg Plane3.constant same))
  else
    exact isFalse (fun same => sameNormal (congrArg Plane3.normal same))

/-- A history of distinct exact planes cannot outgrow an inventory containing all of them. -/
public theorem planeHistory_length_le (history inventory : List (Plane3 Rational))
    (distinct : history.Nodup) (inside : ∀ plane, plane ∈ history → plane ∈ inventory) :
    history.length ≤ inventory.length := by
  let : DecidableEq (Plane3 Rational) := planeEquality
  let choices := Deduplicate.deduplicateCandidates inventory
  have retained (plane : Plane3 Rational) (member : plane ∈ history) : plane ∈ choices :=
    (Deduplicate.mem_deduplicateCandidates plane inventory).mpr (inside plane member)
  exact (Nodup.nodup_length_le_of_mem distinct
    (Deduplicate.deduplicateCandidates_nodup inventory) retained).trans
    (Deduplicate.deduplicateCandidates_length_le inventory)

/-- A pending original repair extends the same unique history within the full plane inventory. -/
private theorem extendedHistory {shared : CommonRefinement first last} {stage : Stage source sourcePoints}
    {survey : Survey shared stage} (saved : Offender survey) (unique : stage.planes.Nodup)
    (inside : ∀ plane, plane ∈ stage.planes → plane ∈ candidatePlanes shared) :
    (saved.plane :: stage.planes).Nodup ∧
      (∀ plane, plane ∈ saved.plane :: stage.planes → plane ∈ candidatePlanes shared) := by
  refine ⟨List.pairwise_cons.mpr ⟨fun plane member same => saved.fresh (same ▸ member), unique⟩, ?_⟩
  intro plane member
  rcases Membership.mem_cons.mp member with same | earlier
  · exact same.symm ▸ saved.mem_candidates
  · exact inside plane earlier

/-- The exact endpoint keeps a unique history and pays one unit for each accepted original repair.

At a terminal stage the budget is still that stage's remaining allowance. Every advanced
constructor records the actual new plane and reduces the fuel by exactly one.
-/
public theorem Sweep.history {shared : CommonRefinement first last} :
    ∀ {stage : Stage source sourcePoints} {fuel : Nat}, (trace : Sweep shared stage fuel) →
      stage.planes.Nodup → (∀ plane, plane ∈ stage.planes → plane ∈ candidatePlanes shared) →
      let final := Sweep.result stage trace
      final.1.planes.Nodup ∧
        (∀ plane, plane ∈ final.1.planes → plane ∈ candidatePlanes shared) ∧
        final.1.planes.length + final.2.1 = stage.planes.length + fuel
  | stage, fuel, .terminal survey reason, unique, inside => by
    rw [result_terminal]
    change stage.planes.Nodup ∧ (∀ plane, plane ∈ stage.planes → plane ∈ candidatePlanes shared) ∧
      stage.planes.length + fuel = stage.planes.length + fuel
    exact ⟨unique, inside, rfl⟩
  | stage, _, .advanced survey saved step ready after reads tail, unique, inside => by
    rw [result_advanced]
    have read : after.planes = saved.plane :: stage.planes :=
      (congrArg Stage.planes reads).trans (step.accept_planes ready)
    have next := extendedHistory saved unique inside
    rw [← read] at next
    have final := history tail next.1 next.2
    have rest := final.2.2
    rw [read, List.length_cons] at rest
    exact ⟨final.1, final.2.1, rest.trans (by omega0)⟩

/-- The retained terminal branch used every available step and still has a fresh geometric repair. -/
@[expose] public def Terminal.Exhausted {shared : CommonRefinement first last} {stage : Stage source sourcePoints}
    {survey : Survey shared stage} {fuel : Nat} : Terminal survey fuel → Prop
  | .exhausted _ _ => True
  | _ => False

/-- A fresh pending repair beside a unique spent history strictly exceeds any exhausted adequate budget. -/
private theorem Terminal.not_exhausted {shared : CommonRefinement first last} {stage : Stage source sourcePoints}
    {survey : Survey shared stage} {fuel : Nat} (reason : Terminal survey fuel)
    (unique : stage.planes.Nodup) (inside : ∀ plane, plane ∈ stage.planes → plane ∈ candidatePlanes shared)
    (enough : sufficientFuel shared ≤ stage.planes.length + fuel) : ¬ reason.Exhausted := by
  intro exhausted
  cases reason with
  | complete _ | outsideRoot _ _ _ | oneSide _ _ _ _ | straddles _ _ _ _ | coordinates _ _ _ _ =>
    exact exhausted
  | exhausted zero saved =>
    have larger := extendedHistory saved unique inside
    have bound := planeHistory_length_le (saved.plane :: stage.planes) (candidatePlanes shared) larger.1 larger.2
    rw [List.length_cons, candidatePlanes_length] at bound
    rw [zero, Nat.add_zero] at enough
    exact Nat.not_succ_le_self stage.planes.length (bound.trans enough)

/-- An actual repair sweep with adequate fuel cannot terminate in budget exhaustion.

The hypothesis accounts for any original planes already certified at the initial stage.
The theorem retains all other typed terminal outcomes of the same execution.
-/
public theorem Sweep.not_exhausted {shared : CommonRefinement first last} {stage : Stage source sourcePoints}
    {fuel : Nat} (trace : Sweep shared stage fuel) (unique : stage.planes.Nodup)
    (inside : ∀ plane, plane ∈ stage.planes → plane ∈ candidatePlanes shared)
    (enough : sufficientFuel shared ≤ stage.planes.length + fuel) :
    ¬ (Sweep.result stage trace).2.2.2.Exhausted := by
  have counted := trace.history unique inside
  exact (Sweep.result stage trace).2.2.2.not_exhausted counted.1 counted.2.1
    (enough.trans_eq counted.2.2.symm)

/-- From the original empty history, using 54 attempts per common leaf suffices to rule out exhaustion. -/
public theorem Sweep.sufficientFuel_not_exhausted {shared : CommonRefinement first last}
    {stage : Stage source sourcePoints} (trace : Sweep shared stage (sufficientFuel shared))
    (empty : stage.planes = []) : ¬ (Sweep.result stage trace).2.2.2.Exhausted := by
  apply trace.not_exhausted
  · rw [empty]
    exact List.nodup_nil
  · intro plane member
    rw [empty] at member
    nomatch member
  · rw [empty, List.length_nil, Nat.zero_add]

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut
