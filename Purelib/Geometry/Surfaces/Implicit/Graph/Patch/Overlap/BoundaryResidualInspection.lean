module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.BoundaryResidualCompletion
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Fin.Check

/-! # Check directed coverage of two original graph partitions and their boundary strips -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Boundary.Subedge

open Purelib.Data.Fin renaming Check → FiniteCheck
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.Geometry.Triangles.BoxRefinement.AreaAlignment (BoundaryInspection)
open Purelib.Geometry.Triangles.BoxRefinement.RectangleCover (TriangleScan)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Boundary.Subedge.Bound

variable {equation : Sparse Rational 3} {firstBox lastBox : Box} {firstAxis lastAxis : Fin 3}
  {first : Patch equation firstBox firstAxis} {last : Patch equation lastBox lastAxis}
  {ranges : DerivativeRanges equation firstBox} {residual : Rational}
  {sourceCount stripCount faceCount : Nat}
  {triangles : Fin stripCount → Triangle} {sides : Fin stripCount → Fin 3}
  {edges : ∀ i, Subedge first (triangles i) (sides i)}

/-- The cut work at every original target triangle, indexed by the actual projected source and strip banks. -/
public abbrev Arrangement (projected : Fin sourceCount → CoordinateTriangle)
    (bounds : ∀ i, Bound (edges i) ranges residual) (chart : Patch equation lastBox lastAxis)
    (faces : Fin faceCount → CoordinateTriangle) :=
  DependentVector (fun i => TriangleScan (placementFaces projected bounds chart) (faces i))

namespace Arrangement

variable {projected : Fin sourceCount → CoordinateTriangle}
  {bounds : ∀ i, Bound (edges i) ranges residual} {faces : Fin faceCount → CoordinateTriangle}

/-- Materialize each actual target cut and its placement decisions once. -/
public def inspect (projected : Fin sourceCount → CoordinateTriangle)
    (bounds : ∀ i, Bound (edges i) ranges residual) (chart : Patch equation lastBox lastAxis)
    (faces : Fin faceCount → CoordinateTriangle) : Arrangement projected bounds chart faces :=
  DependentVector.ofFn fun i => inspectPlacements projected bounds chart (faces i)

/-- Every actual target child has a retained source or strip owner. -/
public abbrev Complete (scans : Arrangement projected bounds last faces) : Prop :=
  ∀ i atom, ((scans.get i).placements.get atom).Complete

/-- Each actual projected source comparison retains its original directed-boundary check and exact provenance. -/
public abbrev SourceChecks (scans : Arrangement projected bounds last faces) (complete : scans.Complete) :=
  DependentVector (fun source =>
    {saved : BoundaryInspection [projected source]
      ((sourceOccurrences scans.get complete source).map fun atom => (scans.get atom.1).work.leaves.get atom.2) //
      saved = inspectProjectedSource scans.get complete source})

/-- A source check is true exactly when its actual retained unmatched directed edges are empty. -/
public abbrev SourceChecks.Matched {scans : Arrangement projected bounds last faces}
    {complete : scans.Complete} (checks : SourceChecks scans complete) : Prop :=
  ∀ source, (checks.get source).val.residual = []

/-- Read the checked directed equality on the original source comparison. -/
public theorem SourceChecks.read {scans : Arrangement projected bounds last faces}
    {complete : scans.Complete} {checks : SourceChecks scans complete} (matched : checks.Matched) :
    ∀ source, (inspectProjectedSource scans.get complete source).residual = [] :=
  fun source => (checks.get source).property ▸ matched source

/-- Each actual strip retains its completion and the typed result of checking its original boundary and atoms. -/
public abbrev StripChecks (scans : Arrangement projected bounds last faces) (complete : scans.Complete) :=
  DependentVector (fun strip => (trial : Completion (bounds strip) last
    (residueFaces scans.get complete strip)) × trial.Outcome)

/-- A retained strip completion carries both of its original success proofs. -/
public def StripChecks.Complete {scans : Arrangement projected bounds last faces} {complete : scans.Complete}
    (checks : StripChecks scans complete) (strip : Fin stripCount) : Prop :=
  match (checks.get strip).2 with
  | .accepted _ _ => True
  | .unmatched _ | .orientation .. => False

/-- Read the exact directed equality and signed orientation at every retained atom of an accepted strip. -/
public theorem StripChecks.payment {scans : Arrangement projected bounds last faces} {complete : scans.Complete}
    (checks : StripChecks scans complete) (strip : Fin stripCount) (accepted : checks.Complete strip) :
    (checks.get strip).1.boundary.residual = [] ∧ ∀ atom, (checks.get strip).1.OrientedAt atom := by
  unfold StripChecks.Complete at accepted
  cases outcome : (checks.get strip).2 with
  | accepted matched oriented => exact ⟨matched, oriented⟩
  | unmatched _ =>
    rw [outcome] at accepted
    exact False.elim accepted
  | orientation _ _ _ =>
    rw [outcome] at accepted
    exact False.elim accepted

/-- Check all actual cached strip outcomes and retain the first reported failing original strip index. -/
public def StripChecks.verify {scans : Arrangement projected bounds last faces} {complete : scans.Complete}
    (strips : StripChecks scans complete) : FiniteCheck strips.Complete :=
  letI : DecidablePred strips.Complete := fun strip => by
    unfold StripChecks.Complete
    cases (strips.get strip).2
    · exact .isTrue True.intro
    · exact .isFalse id
    · exact .isFalse id
  FiniteCheck.check strips.Complete

/-- Inspect the original strip completions of a retained target placement without requiring full source coverage. -/
public def inspectAssignedStrips (scans : Arrangement projected bounds last faces) (complete : scans.Complete) :
    scans.StripChecks complete :=
  DependentVector.ofFn fun strip =>
    let trial := inspectPlacedCompletion scans.get complete strip
    ⟨trial, trial.verify⟩

set_option genInjectivity false in
/-- The coverage checker retains only the stages permitted by the actual original preceding decisions.

Inconclusive outcomes keep the attempted indexed stage and an exact failed
occurrence. Those cached attempts preserve the other possible failures.
Acceptance keeps both complete matching banks and their original atom assignments.
-/
public inductive Outcome (scans : Arrangement projected bounds last faces) where
  /-- The actual original target child has no assigned containing face. -/
  | unplaced (face : Fin faceCount) (atom : Fin (scans.get face).work.leaves.length)
      (missing : ¬ ((scans.get face).placements.get atom).Complete)
  /-- Some actual projected source face has surviving unmatched directed edges. -/
  | sourceBoundary (complete : scans.Complete) (checks : SourceChecks scans complete) (source : Fin sourceCount)
      (unmatched : ¬ (checks.get source).val.residual = [])
  /-- Some actual strip failed either its directed completion or its signed orientation check. -/
  | stripBoundary (complete : scans.Complete) (sources : SourceChecks scans complete) (matched : sources.Matched)
      (strips : StripChecks scans complete) (strip : Fin stripCount) (failed : ¬ strips.Complete strip)
  /-- The original target placements, projected source boundaries and original strip completions all check. -/
  | accepted (complete : scans.Complete) (sources : SourceChecks scans complete) (matched : sources.Matched)
      (strips : StripChecks scans complete) (paid : ∀ strip, strips.Complete strip)

/-- Check the actual original source and strip boundary comparisons following successful target placement. -/
private def verifyAssigned (scans : Arrangement projected bounds last faces) (complete : scans.Complete) :
    scans.Outcome :=
  let sources : SourceChecks scans complete :=
    DependentVector.ofFn fun source => ⟨inspectProjectedSource scans.get complete source, rfl⟩
  letI : DecidablePred (fun source => (sources.get source).val.residual = []) :=
    fun source => (sources.get source).val.checked
  match FiniteCheck.check (fun source => (sources.get source).val.residual = []) with
  | .invalid source unmatched => .sourceBoundary complete sources source unmatched
  | .valid matched =>
    let strips := scans.inspectAssignedStrips complete
    match strips.verify with
    | .invalid strip failed => .stripBoundary complete sources matched strips strip failed
    | .valid paid => .accepted complete sources matched strips paid

/-- Check the original indexed target placements, exact projected source boundaries and strip completions. -/
public def verify (scans : Arrangement projected bounds last faces) : scans.Outcome :=
  let ready := fun face => ∀ atom, ((scans.get face).placements.get atom).Complete
  letI : DecidablePred ready := fun face =>
    match (scans.get face).verify with
    | .covered complete => .isTrue complete
    | .unresolved atom missing => .isFalse (fun all => missing (all atom))
  match FiniteCheck.check ready with
  | .valid complete => verifyAssigned scans complete
  | .invalid face failed =>
    match (scans.get face).verify with
    | .covered complete => False.elim (failed complete)
    | .unresolved atom missing => .unplaced face atom missing

end Arrangement
end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Boundary.Subedge
