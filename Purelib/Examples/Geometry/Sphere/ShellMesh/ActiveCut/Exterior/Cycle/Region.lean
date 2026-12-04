module

public import Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut.Exterior.Cycle
public import Purelib.Topology.Surface.Triangulation.FaceRegion
import Purelib.Data.Fin
import Purelib.Data.Fin.Check

/-! # Match an extracted original face region to its checked boundary cycle -/

namespace Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut.Exterior

open Purelib.Data.Fin (Check existsDecidable)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Sphere (equation)
open Purelib.Geometry.Surfaces.Implicit (MeshProposal SectionInput SectionMesh)
open Purelib.Geometry.Surfaces.Implicit.SectionInput (Prepared)
open Purelib.Topology.Surface.Triangulation (RegionProposal)

variable {box : Box} {input : SectionInput box} {prepared : Prepared input equation}
  {keys : MeshProposal prepared.flat.source} {mesh : SectionMesh keys}
  {vertices faces extra : Nat} {leaves : List Nat}

/-- Membership of a selected original face is the same leaf test as its boundary occurrence. -/
@[expose] public def Part (mesh : SectionMesh keys) (leaves : List Nat) (face : Fin prepared.flat.faceCount) : Prop :=
  InLeaves mesh leaves ⟨face, 0⟩

/-- Decide the selected original leaf membership at the same original face. -/
public instance (mesh : SectionMesh keys) (leaves : List Nat) (face : Fin prepared.flat.faceCount) :
    Decidable (Part mesh leaves face) := by
  unfold Part
  infer_instance

variable {proposal : RegionProposal mesh.owner vertices faces} {entries : Fin (extra + 1) → Occurrence mesh}
  {names : Fin (extra + 1) → Fin 11}

/-- An extracted boundary occurrence reads the actual original directed edge of the checked cycle. -/
@[expose] public def BoundaryMatch (region : proposal.Accepted (Part mesh leaves))
    (entries : Fin (extra + 1) → Occurrence mesh) (localIndex : Fin region.triangulation.boundary.length)
    (originalIndex : Fin (extra + 1)) : Prop :=
  let edge := region.triangulation.boundary.get localIndex
  let original := (corner mesh (entries originalIndex)).edge
  proposal.vertex edge.start = original.start ∧ proposal.vertex edge.finish = original.finish

/-- Decide the two original endpoint readbacks of one displayed boundary occurrence. -/
public instance (region : proposal.Accepted (Part mesh leaves)) (entries : Fin (extra + 1) → Occurrence mesh)
    (localIndex : Fin region.triangulation.boundary.length) (originalIndex : Fin (extra + 1)) :
    Decidable (BoundaryMatch region entries localIndex originalIndex) := by
  unfold BoundaryMatch
  infer_instance

/-- The extracted face region's complete geometric boundary is the same checked original cycle. -/
public structure RegionBoundary (region : proposal.Accepted (Part mesh leaves))
    (_cycle : Cycle mesh leaves entries names) : Prop where
  /-- The original oriented patch and its compact realization count the same boundary occurrences. -/
  length_eq : region.triangulation.boundary.length = extra + 1
  /-- Every inferred compact edge matches an actual selected original pair. -/
  toOriginal : ∀ localIndex, ∃ originalIndex, BoundaryMatch region entries localIndex originalIndex
  /-- Every actual selected original pair is retained by the extracted region. -/
  fromOriginal : ∀ originalIndex, ∃ localIndex, BoundaryMatch region entries localIndex originalIndex

set_option genInjectivity false in
/-- Verification exposes the original local or cycle position of a failed boundary comparison. -/
public inductive RegionBoundaryCheck (region : proposal.Accepted (Part mesh leaves))
    (cycle : Cycle mesh leaves entries names) where
  /-- There are different numbers of oriented occurrences. -/
  | length (different : region.triangulation.boundary.length ≠ extra + 1)
  /-- A derived local boundary occurrence has no original owner on the cycle. -/
  | extraEdge (index : Fin region.triangulation.boundary.length)
      (failed : ¬ ∃ original, BoundaryMatch region entries index original)
  /-- An actual original occurrence of the cycle is absent from the local boundary. -/
  | missing (index : Fin (extra + 1)) (failed : ¬ ∃ localIndex, BoundaryMatch region entries localIndex index)
  /-- The actual extracted region matches the original cycle. -/
  | matched (saved : RegionBoundary region cycle)

/-- Compare the actual extracted region to its complete checked oriented original cycle. -/
public def checkRegionBoundary (region : proposal.Accepted (Part mesh leaves))
    (cycle : Cycle mesh leaves entries names) : RegionBoundaryCheck region cycle := by
  if same : region.triangulation.boundary.length = extra + 1 then
    letI (localIndex : Fin region.triangulation.boundary.length) :
        Decidable (∃ original, BoundaryMatch region entries localIndex original) :=
      existsDecidable (extra + 1) _
    letI (index : Fin (extra + 1)) : Decidable (∃ localIndex, BoundaryMatch region entries localIndex index) :=
      existsDecidable region.triangulation.boundary.length _
    match Check.check (fun localIndex => ∃ original, BoundaryMatch region entries localIndex original) with
    | .invalid index failed => exact .extraEdge index failed
    | .valid toOriginal =>
      match Check.check (fun original => ∃ localIndex, BoundaryMatch region entries localIndex original) with
      | .invalid index failed => exact .missing index failed
      | .valid fromOriginal => exact .matched ⟨same, toOriginal, fromOriginal⟩
  else exact .length same

end Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut.Exterior
