module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.HomotopyMeshEndpoint
import Purelib.Data.List.Deduplicate

/-! # Checked endpoint attachment using original subdivision planes -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples.AtTime.RetainedMesh

open Purelib.Data.List.Deduplicate (deduplicateCandidates)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Polynomial.Multivariate (Sparse)
open SectionInput (Prepared)

variable {box : Box} {first last : box.Partition} {input : SectionInput box} {equation : Sparse Rational 3}
  {source : SectionVolume equation first} {target : SectionVolume equation last}
  {shared : CommonRefinement first last} {saved : Samples source target shared}
  {time : Rational} {sample : AtTime saved time} {proper : box.Proper} {attempt : MeshCheck sample proper}

/-- Read the planes of the actual original binary box subdivision in tree order. -/
private def splitPlanes : {region : Box} → region.Partition → List (Fin 3 × Rational)
  | _, .leaf _ => []
  | _, .split cut low high => (cut.direction, cut.value) :: (splitPlanes low ++ splitPlanes high)

/-- Try each distinct coordinate plane of the actual original subdivision at most once. -/
public def subdivisionPlanes (partition : box.Partition) : List (Fin 3 × Rational) :=
  deduplicateCandidates (splitPlanes partition)

variable (common : RetainedMesh attempt) (original : Prepared input equation)
  {proposal : MeshProposal original.flat.source} (mesh : SectionMesh proposal)

/-- One original candidate plane checks both complete endpoint triangulations. -/
public abbrev CutAttempt (plane : Fin 3 × Rational) :=
  SectionMesh.AxisReplacement mesh common.mesh
    (fun vertex => (proposal.keys vertex).position original.ambient.proposal.positions)
    (fun vertex => ((MeshProposal.ofSource common.flat.source).keys vertex).position saved.ambient.proposal.positions)
    plane.1 plane.2

/-- Recover the whole Euler agreement proved by a successful original axis replacement. -/
public def cutEuler? {plane : Fin 3 × Rational} :
    common.CutAttempt original mesh plane → Option (PLift (mesh.euler = common.mesh.euler))
  | .compared _ _ (.aligned paid) =>
    some ⟨mesh.euler_eq_owner.trans (paid.euler_eq.trans common.mesh.euler_eq_owner.symm)⟩
  | _ => none

set_option genInjectivity false in
/-- Try the original subdivision planes in order with a finite allowance.

Every consumed candidate retains its actual complete comparison, including
the original straddling face, seam or exterior obstruction on failure.
The type retains the untried original tail if the allowance runs out.
-/
public inductive PlaneSearch : Nat → List (Fin 3 × Rational) → Type
  /-- Every offered original candidate has been examined. -/
  | exhausted (remaining : Nat) : PlaneSearch remaining []
  /-- The remaining original candidates are untried at this finite allowance. -/
  | limited (plane : Fin 3 × Rational) (tail : List (Fin 3 × Rational)) : PlaneSearch 0 (plane :: tail)
  /-- The earliest successful original plane has its exact comparison and payoff. -/
  | paid (remaining : Nat) (plane : Fin 3 × Rational) (tail : List (Fin 3 × Rational))
      (checked : common.CutAttempt original mesh plane)
      (computed : checked = common.checkAxisReplacement original mesh plane.1 plane.2)
      (paid : PLift (mesh.euler = common.mesh.euler))
      (success : cutEuler? common original mesh checked = some paid) :
      PlaneSearch (remaining + 1) (plane :: tail)
  /-- This original plane could not certify the comparison, so the search continues. -/
  | refused (remaining : Nat) (plane : Fin 3 × Rational) (tail : List (Fin 3 × Rational))
      (checked : common.CutAttempt original mesh plane)
      (computed : checked = common.checkAxisReplacement original mesh plane.1 plane.2)
      (unpaid : cutEuler? common original mesh checked = none)
      (later : PlaneSearch remaining tail) : PlaneSearch (remaining + 1) (plane :: tail)

/-- Check each original offered plane once and stop at the first geometric comparison that pays. -/
private def searchPlanes : (budget : Nat) → (planes : List (Fin 3 × Rational)) →
    common.PlaneSearch original mesh budget planes
  | budget, [] => .exhausted budget
  | 0, plane :: tail => .limited plane tail
  | budget + 1, plane :: tail =>
    let checked := common.checkAxisReplacement original mesh plane.1 plane.2
    match computed : cutEuler? common original mesh checked with
    | some paid => .paid budget plane tail checked rfl paid computed
    | none => .refused budget plane tail checked rfl computed (searchPlanes budget tail)

/-- Read the first successful original candidate and its complete checked geometry. -/
public def PlaneSearch.acceptedCut? {budget : Nat} {planes : List (Fin 3 × Rational)} :
    common.PlaneSearch original mesh budget planes →
      Option ((plane : Fin 3 × Rational) × common.CutAttempt original mesh plane)
  | .paid _ plane _ checked _ _ _ => some ⟨plane, checked⟩
  | .refused _ _ _ _ _ _ later => PlaneSearch.acceptedCut? later
  | _ => none

/-- Read the actual original candidate tail when the allowance was exhausted before a success. -/
public def PlaneSearch.untried {budget : Nat} {planes : List (Fin 3 × Rational)} :
    common.PlaneSearch original mesh budget planes → List (Fin 3 × Rational)
  | .limited plane tail => plane :: tail
  | .refused _ _ _ _ _ _ later => PlaneSearch.untried later
  | _ => []

/-- Read the checked proof of a successful endpoint search from its same retained comparison. -/
public def PlaneSearch.euler? {budget : Nat} {planes : List (Fin 3 × Rational)}
    (search : common.PlaneSearch original mesh budget planes) : Option (PLift (mesh.euler = common.mesh.euler)) :=
  match search.acceptedCut? with
  | none => none
  | some checked => cutEuler? common original mesh checked.2

set_option genInjectivity false in
/-- The exact original indexed match or the retained original subdivision-plane search. -/
public inductive Attachment (budget : Nat) where
  /-- Both actual original indexed meshes match and retain the complete indexed check. -/
  | exact (checked : mesh.PhysicalAlignment common.mesh
      original.ambient.proposal.positions saved.ambient.proposal.positions)
  /-- The direct match and every attempted alternative original cut remain available. -/
  | cuts (direct : mesh.PhysicalCheck common.mesh original.ambient.proposal.positions saved.ambient.proposal.positions)
      (search : common.PlaneSearch original mesh budget (subdivisionPlanes input.partition))

/-- Compare the exact original indexed meshes, then try original coordinate cuts within the supplied allowance. -/
public def attachOriginal (budget : Nat) : common.Attachment original mesh budget :=
  match common.checkPhysicalAlignment original mesh with
  | .aligned checked => .exact checked
  | failure => .cuts failure (searchPlanes common original mesh budget (subdivisionPlanes input.partition))

/-- Read the original Euler agreement when the exact match or a checked cut paid. -/
public def Attachment.euler? {budget : Nat} :
    common.Attachment original mesh budget → Option (PLift (mesh.euler = common.mesh.euler))
  | .exact checked => some ⟨checked.euler_eq⟩
  | .cuts _ search => search.euler?

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples.AtTime.RetainedMesh
