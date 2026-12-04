module

public import Purelib.Topology.Surface.Triangulation.FaceRegion.Excision.Selection
import Purelib.Data.Fin.Check

/-! # Compare exact geometric readings of two checked physical excisions -/

namespace Purelib.Topology.Surface.Triangulation.RegionProposal.Selection

open Purelib.Data.Fin (Check)
open Purelib.Topology.Polygon.Stokes (Triangulation)

variable {Point : Type} {vertices faces : Nat} {owner : Triangulation vertices faces} {gluing : Gluing owner}
  {incidence : Incidence gluing} {member : Fin faces → Prop}

namespace SelectedExcision

/-- Read both endpoints of each retained original directed seam occurrence. -/
public def seamPoints (cut : SelectedExcision incidence member) (position : Fin vertices → Point) :
    List (Point × Point) :=
  List.ofFn fun index =>
    let edge := pairEdge owner (cut.seam index)
    (position edge.start, position edge.finish)

/-- Read the original cyclic corners of every complementary face in retained order. -/
public def exteriorPoints (cut : SelectedExcision incidence member) (position : Fin vertices → Point) :
    List (Point × Point × Point) :=
  List.ofFn fun index =>
    let face := owner.faces (cut.exterior.proposal.face index)
    (position face.first, position face.second, position face.third)

end SelectedExcision

variable {nextVertices nextFaces : Nat} {nextOwner : Triangulation nextVertices nextFaces}
  {nextGluing : Gluing nextOwner} {nextIncidence : Incidence nextGluing} {nextMember : Fin nextFaces → Prop}
  (first : SelectedExcision incidence member) (last : SelectedExcision nextIncidence nextMember)
  (firstPosition : Fin vertices → Point) (lastPosition : Fin nextVertices → Point)

/-- Match the full original directed seam with a chosen last cyclic start. -/
@[expose] public def SameSeam (offset : Fin (last.extra + 1)) : Prop :=
  first.seamPoints firstPosition =
    (last.seamPoints lastPosition).drop offset.val ++ (last.seamPoints lastPosition).take offset.val

set_option genInjectivity false in
/-- Two verified cuts have the same directed physical seam, exterior and independent regional Euler counts.

The retained last start is an actual cyclic index. The two complete
compacted regions remain separate, and the count fields read the original
accepted excisions.
-/
public structure PhysicalReplacement where
  /-- The original last seam occurrence used as cyclic start. -/
  offset : Fin (last.extra + 1)
  /-- The entire matching directed physical seam. -/
  seam : SameSeam first last firstPosition lastPosition offset
  /-- The original complementary faces agree pointwise in their cyclic order. -/
  exterior : first.exteriorPoints firstPosition = last.exteriorPoints lastPosition
  /-- The two compact selected regions have equal independently computed Euler counts. -/
  regionEuler : last.region.accepted.triangulation.eulerCharacteristic =
    first.region.accepted.triangulation.eulerCharacteristic
  /-- The two compact complementary regions have equal independently computed Euler counts. -/
  exteriorEuler : last.exterior.accepted.triangulation.eulerCharacteristic =
    first.exterior.accepted.triangulation.eulerCharacteristic

set_option genInjectivity false in
/-- The actual original seam, complement or regional count disagrees, or the replacement is checked. -/
public inductive PhysicalComparison
  /-- Every possible original last seam start has a geometric mismatch. -/
  | seam (different : ∀ offset, ¬ SameSeam first last firstPosition lastPosition offset)
  /-- The complete complementary physical triangle words differ. -/
  | exterior (different : first.exteriorPoints firstPosition ≠ last.exteriorPoints lastPosition)
  /-- The actual compact selected regions have different Euler counts. -/
  | region (different : last.region.accepted.triangulation.eulerCharacteristic ≠
      first.region.accepted.triangulation.eulerCharacteristic)
  /-- The actual compact complementary regions have different Euler counts. -/
  | exteriorCount (different : last.exterior.accepted.triangulation.eulerCharacteristic ≠
      first.exterior.accepted.triangulation.eulerCharacteristic)
  /-- Both exact cuts support a verified geometric replacement. -/
  | aligned (saved : PhysicalReplacement first last firstPosition lastPosition)

/-- Check the same original geometric cuts before comparing the independently computed regional counts. -/
public def comparePhysical [DecidableEq Point] : PhysicalComparison first last firstPosition lastPosition := by
  let initial := first.seamPoints firstPosition
  let final := last.seamPoints lastPosition
  let compare (offset : Fin (last.extra + 1)) := initial = final.drop offset.val ++ final.take offset.val
  letI (offset : Fin (last.extra + 1)) : Decidable (compare offset) := by
    unfold compare
    infer_instance
  match Check.check (fun offset => ¬ compare offset) with
  | .valid different => exact .seam different
  | .invalid offset rejected =>
    if seam : compare offset then
      if exterior : first.exteriorPoints firstPosition = last.exteriorPoints lastPosition then
        if inside : last.region.accepted.triangulation.eulerCharacteristic =
            first.region.accepted.triangulation.eulerCharacteristic then
          if outside : last.exterior.accepted.triangulation.eulerCharacteristic =
              first.exterior.accepted.triangulation.eulerCharacteristic then
            exact .aligned ⟨offset, seam, exterior, inside, outside⟩
          else exact .exteriorCount outside
        else exact .region inside
      else exact .exterior exterior
    else exact (rejected seam).elim

namespace PhysicalReplacement

variable {first last firstPosition lastPosition} [DecidablePred member] [DecidablePred nextMember]

/-- The two original whole Euler counts agree by the verified original excisions. -/
public theorem euler_eq (saved : PhysicalReplacement first last firstPosition lastPosition) :
    owner.eulerCharacteristic = nextOwner.eulerCharacteristic :=
  (first.checked.euler_eq_of_replacement last.checked saved.regionEuler saved.exteriorEuler).symm

end PhysicalReplacement

end Purelib.Topology.Surface.Triangulation.RegionProposal.Selection
