module

public import Purelib.Curves.Superelliptic.Branches.Holes.RightSource
public import Purelib.Curves.Superelliptic.Branches.Mesh.Sides.Words
public import Purelib.Topology.Chain.PathBoundary
import Purelib.Curves.Superelliptic.Branches.Punctures.Neighbors
import Purelib.RootIsolation.Power.Grid.EdgeBank.Cell
import Purelib.RootIsolation.Power.Mesh.Exterior.Words.Prefix
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse

/-! # Native lift of the original ascending right-hand passage of a hole -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.RootIsolation.Power.Grid (EdgeBank FrameBank)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

variable {sheets chosenDepth : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : RootDegree}
  {frames : FrameBank bank.grid degree} {edges : EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}

/-- The east ordinary cell's left side is exactly the reversed original hole right-side word. -/
private theorem right_inward_keys :
    let box := (faces.holes[hole.val]'hole.isLt).cell.box
    let neighbor := (faces.regularAt ((neighbors.get hole).get .right).val).cell.box
    PreparedBoxBoundary.reverseEdges (GridSide.right.edges chosenDepth box) =
      GridSide.left.edges chosenDepth neighbor := by
  let box := (faces.holes[hole.val]'hole.isLt).cell.box
  let neighbor := (faces.regularAt ((neighbors.get hole).get .right).val).cell.box
  have extent : box.yLower = neighbor.yLower ∧ box.yUpper = neighbor.yUpper ∧ box.xUpper = neighbor.xLower :=
    ((neighbors.get hole).get .right).property
  change PreparedBoxBoundary.reverseEdges
    (PreparedBoxBoundary.verticalEdges chosenDepth box.xUpper box.yLower box.yUpper) =
      PreparedBoxBoundary.reverseEdges
        (PreparedBoxBoundary.verticalEdges chosenDepth neighbor.xLower neighbor.yLower neighbor.yUpper)
  rewrite [extent.1, extent.2.1, extent.2.2]
  rfl

/-- Read the original signed exterior position of one ascending hole child in its saved east cell. -/
private def rightPosition (boundary : exteriors.HoleBoundary neighbors hole) (child : Fin (2 ^ chosenDepth)) :
    Fin (exteriors.get ((neighbors.get hole).get .right).val).entries.length :=
  let selected := boundary.rightSource child
  let occurrence := boundary.occurrence selected.val
  Fin.cast (congrArg (fun face => (exteriors.get face).entries.length) selected.property.2) occurrence.position

/-- The saved inward right-side arc uses the original cached east-cell left occurrences in their native order.

Every entry is read at the same retained bounded position and retains its
original signed payload. The right-side ordinal is reversed exactly once
for the east cell's descending orientation.
-/
public def rightLocatedWord (boundary : exteriors.HoleBoundary neighbors hole) :
    let face := ((neighbors.get hole).get .right).val
    Exterior.LocatedWord (exteriors.get face) (GridSide.left.edges chosenDepth (faces.regularAt face).cell.box) := by
  let face := ((neighbors.get hole).get .right).val
  let box := (faces.holes[hole.val]'hole.isLt).cell.box
  let neighbor := (faces.regularAt face).cell.box
  let upward := GridSide.right.edges chosenDepth box
  let downward := GridSide.left.edges chosenDepth neighbor
  let position := fun index : Fin (2 ^ chosenDepth) => rightPosition boundary index.rev
  let positions := List.ofFn position
  let entries := positions.map (exteriors.get face).entryAt
  let key := fun entry : Entry (refined.mesh face).vertices × Bool => signedKey entry.1 entry.2
  have ordered : List.ofFn (fun i : Fin (2 ^ chosenDepth) => key ((exteriors.get face).entryAt (position i))) =
      downward := by
    have shape : PreparedBoxBoundary.reverseEdges upward = downward :=
      right_inward_keys (neighbors := neighbors) (hole := hole) (chosenDepth := chosenDepth)
    have upSize : upward.length = 2 ^ chosenDepth := GridSide.right.edges_length chosenDepth box
    have downSize : downward.length = 2 ^ chosenDepth := GridSide.left.edges_length chosenDepth neighbor
    have write := OfFn.Basic.ofFn_congr_size downSize.symm
      (fun i : Fin (2 ^ chosenDepth) => key ((exteriors.get face).entryAt (position i)))
      (fun i : Fin downward.length => downward[i.val]'i.isLt) (by
        intro i j same
        let selected := boundary.rightSource i.rev
        let inward := boundary.occurrence selected.val
        let original := Exteriors.Occurrence.ofIndex exteriors face (position i)
        have occurrence : original = inward :=
          Exteriors.Occurrence.eq_of_indices original inward selected.property.2.symm rfl
        have cached : key ((exteriors.get face).entryAt (position i)) = inward.key :=
          congrArg Exteriors.Occurrence.key occurrence
        have bound : i.val < upward.length := i.isLt.trans_eq upSize.symm
        have reflected : upward.length - (i.val + 1) = i.rev.val := congrArg (· - (i.val + 1)) upSize
        have indexBound : upward.length - (i.val + 1) < upward.length :=
          reflected.symm ▸ i.rev.isLt.trans_eq upSize.symm
        have reverseBound : i.val < upward.reverse.length := bound.trans_eq (Reverse.length_reverse _).symm
        have inwardBound : i.val < (PreparedBoxBoundary.reverseEdges upward).length :=
          bound.trans_eq (PreparedBoxBoundary.reverseEdges_length _).symm
        have reverseRead := (Reverse.getElem_reverse upward i.val bound reverseBound indexBound).trans
          (getElem_congr (Eq.refl upward) reflected indexBound)
        have swapRead := (Map.getElem_map Prod.swap upward.reverse i.val reverseBound inwardBound).trans
          (congrArg Prod.swap reverseRead)
        have coordinate := (Prod.swap_swap inward.key).symm.trans (congrArg Prod.swap selected.property.1)
        exact cached.trans (coordinate.trans (swapRead.symm.trans (getElem_congr shape same inwardBound))))
    exact write.trans (OfFn.Basic.ofFn_getElem downward)
  refine ⟨positions, entries, rfl, ?_⟩
  change (positions.map (exteriors.get face).entryAt).map key = downward
  exact (Map.map_map key (exteriors.get face).entryAt positions).trans
    (OfFn.Basic.map_ofFn.trans ordered)

/-- The retained signed move table contains one original entry per ascending child. -/
public theorem rightLocatedWord_size (boundary : exteriors.HoleBoundary neighbors hole) :
    boundary.rightLocatedWord.entries.length = 2 ^ chosenDepth :=
  (Exterior.LocatedWord.entries_position_length boundary.rightLocatedWord).trans OfFn.Basic.length_ofFn

/-- The reflected child index in the retained move table reads the same original signed hole occurrence.

Only the bounded exterior position is compared. The stored hole and east
cell retain their original entries, with no new location query.
-/
public theorem rightLocatedWord_position (boundary : exteriors.HoleBoundary neighbors hole)
    (child : Fin (2 ^ chosenDepth)) :
    let word := boundary.rightLocatedWord
    let index := Fin.cast (rightLocatedWord_size boundary).symm child.rev
    (word.exteriorPosition index).val = (boundary.occurrence (boundary.rightSource child).val).position.val := by
  let position := fun index : Fin (2 ^ chosenDepth) => rightPosition boundary index.rev
  have bound : child.rev.val < (List.ofFn position).length :=
    child.rev.isLt.trans_eq OfFn.Basic.length_ofFn.symm
  have read := OfFn.Basic.getElem_ofFn position child.rev bound
  exact (congrArg Fin.val read).trans (congrArg (fun i => (rightPosition boundary i).val) (Fin.rev_rev child))

/-- Lift the saved inward right-side word at the upper sheet paid by the original ascending grid edge.

The bottom grid sheet is unchanged. The stored full positive connection
pays its corresponding upper sheet, whose original east-cell corner
classification starts the actual downward lift of the cached word.
-/
public def rightLift (boundary : exteriors.HoleBoundary neighbors hole) (sheet : Fin degree.value) :
    let face := ((neighbors.get hole).get .right).val
    let original := faces.holes[hole.val]'hole.isLt
    let upper := (edges.vertical original.cell original.member true).matching.forward sheet
    Exterior.LiftedWord (exteriors.get face) (GridSide.left.edges chosenDepth (faces.regularAt face).cell.box)
      ((Side.startCorner refined face .left).label upper) :=
  let face := ((neighbors.get hole).get .right).val
  let original := faces.holes[hole.val]'hole.isLt
  let upper := (edges.vertical original.cell original.member true).matching.forward sheet
  let localSheet := (Side.startCorner refined face .left).label upper
  let located := boundary.rightLocatedWord
  ⟨located, liftEntries located.entries localSheet, rfl⟩

/-- The original lift uses precisely the same cached bounded right-side positions and entries. -/
public theorem rightLift_located (boundary : exteriors.HoleBoundary neighbors hole) (sheet : Fin degree.value) :
    (boundary.rightLift sheet).1 = boundary.rightLocatedWord := (rfl)

/-- The original lifted side has the same finite extent as the retained right-side subdivision. -/
public theorem rightLift_size (boundary : exteriors.HoleBoundary neighbors hole) (sheet : Fin degree.value) :
    (boundary.rightLift sheet).edges.length = 2 ^ chosenDepth :=
  ((boundary.rightLift sheet).entries_length).trans
    ((congrArg (fun located => located.entries.length) (rightLift_located boundary sheet)).trans
      (rightLocatedWord_size boundary))

/-- The exact downward lift connects the two original native corners at their paid ascending grid sheets.

The original east-cell left side runs from the upper sheet back to the
supplied bottom sheet. Its cached coarse side action is the inverse of
the same ascending hole-side connection, by the retained shared extents.
-/
public theorem rightLift_endpoints (boundary : exteriors.HoleBoundary neighbors hole) (sheet : Fin degree.value) :
    let face := ((neighbors.get hole).get .right).val
    let original := faces.holes[hole.val]'hole.isLt
    let upper := (edges.vertical original.cell original.member true).matching.forward sheet
    PathEndpoints OrientedEdge.start OrientedEdge.finish (boundary.rightLift sheet).edges
      ((Side.startCorner refined face .left).index upper)
      ((Side.finishCorner refined face .left).index sheet) := by
  let face := ((neighbors.get hole).get .right).val
  let cell := (faces.regularAt face).cell
  let original := faces.holes[hole.val]'hole.isLt
  let positive := (edges.vertical original.cell original.member true).matching
  let upper := positive.forward sheet
  let down := Side.matching refined face .left
  have extent : original.cell.box.yLower = cell.box.yLower ∧ original.cell.box.yUpper = cell.box.yUpper ∧
      original.cell.box.xUpper = cell.box.xLower := ((neighbors.get hole).get .right).property
  have shared : positive = (edges.vertical cell (faces.regularAt face).member false).matching :=
    edges.vertical_matching_eq original.cell cell original.member (faces.regularAt face).member
      true false extent.2.2 extent.1 extent.2.1
  have backwards : down.forward upper = sheet :=
    (congrArg (fun matching : Fin.Bijection degree.value degree.value => matching.backward upper) shared.symm).trans
      (positive.backward_forward sheet)
  have path := Side.endpoints refined face .left upper (boundary.rightLift sheet)
  exact path.castFinish (congrArg (Side.finishCorner refined face .left).index backwards)

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
