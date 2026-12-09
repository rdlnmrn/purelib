module

import Purelib.Curves.Superelliptic.Branches.Holes.Segments
public import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Vertices
import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Cycle
import Purelib.Curves.Superelliptic.Branches.Mesh.Corners
import Purelib.Curves.Superelliptic.Branches.Holes.Continuation
import Purelib.Curves.Superelliptic.Branches.Punctures.Boundary
import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.RootIsolation.Power.Grid.EdgeBank.Cell
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Path
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.Riemann.Meshes.GridLiftedDualSteps

/-! The actual retained inward hole return is compared through the same
neighbor side transports and corner classifications to the inverse of its
original grid-cell boundary action. No monodromy comparison is supplied.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Geometry.Rectangle.Partition
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells} {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {boundary : exteriors.HoleBoundary neighbors hole}

/-- A retained side source reads its same original cached neighbor corner at both endpoint selectors. -/
private theorem turnCorner_neighbor (boundary : exteriors.HoleBoundary neighbors hole)
    (first : Fin boundary.keys.length) (side : GridSide) (firstSide : boundary.side first = side) (other : GridSide) :
    boundary.turnCorner first other =
      (⟨((neighbors.get hole).get side).val, (side.neighborCorner other).1, (side.neighborCorner other).2⟩ :
        refined.Corner) := by
  have location := (boundary.face_eq first).trans
    (congrArg (fun direction => ((neighbors.get hole).get direction).val) firstSide)
  unfold turnCorner
  rewrite [firstSide]
  exact congrArg (fun face => (face, side.neighborCorner other)) location

/-- The actual upward left-side word intertwines its two original neighbor corners with the same grid edge.

The retained left neighbor shares the hole's vertical extents and boundary
coordinate. Its complete positive right side uses the same cached grid edge.
-/
private theorem left_grid (boundary : exteriors.HoleBoundary neighbors hole) (first : Fin boundary.keys.length)
    (firstSide : boundary.side first = .left) (sheet : Fin degree.value) :
    let box := (faces.holes[hole.val]'hole.isLt).cell.box
    (Fin.Bijection.along (fun edge => EdgeBank.lookup edge.1 edge.2
      (refined.moves ((neighbors.get hole).get .left).val).entries)
        (PreparedBoxBoundary.verticalEdges cells.depth box.xLower box.yLower box.yUpper)).forward
          ((boundary.turnCorner first .bottom).label sheet) =
      (boundary.turnCorner first .top).label
        ((edges.vertical (faces.holes[hole.val]'hole.isLt).cell
          (faces.holes[hole.val]'hole.isLt).member false).matching.forward sheet) := by
  let face := ((neighbors.get hole).get .left).val
  let cell := (faces.regularAt face).cell
  let original := faces.holes[hole.val]'hole.isLt
  have matching : original.cell.box.yLower = cell.box.yLower ∧ original.cell.box.yUpper = cell.box.yUpper ∧
      original.cell.box.xLower = cell.box.xUpper := ((neighbors.get hole).get .left).property
  rewrite [turnCorner_neighbor boundary first .left firstSide .bottom,
    turnCorner_neighbor boundary first .left firstSide .top]
  have actual := ((refined.moves face).along_vertical cells.depth cell.box.xUpper
    cell.box.yLower cell.box.yUpper _).trans (refined.vertical_comparison face true sheet)
  have common := edges.vertical_matching_eq cell original.cell (faces.regularAt face).member original.member
    true false matching.2.2.symm matching.1.symm matching.2.1.symm
  have result := actual.trans (congrArg (fun matching : Fin.Bijection degree.value degree.value =>
    ((cells.get face).comparison.corners true true).target (matching.forward sheet)) common)
  have sameWord : PreparedBoxBoundary.verticalEdges cells.depth original.cell.box.xLower
      original.cell.box.yLower original.cell.box.yUpper =
        PreparedBoxBoundary.verticalEdges cells.depth cell.box.xUpper cell.box.yLower cell.box.yUpper := by
    rewrite [matching.1, matching.2.1, matching.2.2]
    rfl
  exact (congrArg (fun word => (Fin.Bijection.along (fun edge => EdgeBank.lookup edge.1 edge.2
    (refined.moves face).entries) word).forward (((cells.get face).comparison.corners true false).target sheet))
      sameWord).trans result

/-- The actual rightward top-side word retains the original neighbor corner labels and cached grid transport.

The retained top neighbor shares both horizontal endpoints. Its complete
positive bottom side is compared through its original corner classifications.
-/
private theorem top_grid (boundary : exteriors.HoleBoundary neighbors hole) (first : Fin boundary.keys.length)
    (firstSide : boundary.side first = .top) (sheet : Fin degree.value) :
    let box := (faces.holes[hole.val]'hole.isLt).cell.box
    (Fin.Bijection.along (fun edge => EdgeBank.lookup edge.1 edge.2
      (refined.moves ((neighbors.get hole).get .top).val).entries)
        (PreparedBoxBoundary.horizontalEdges cells.depth box.xLower box.xUpper box.yUpper)).forward
          ((boundary.turnCorner first .left).label sheet) =
      (boundary.turnCorner first .right).label
        ((edges.horizontal (faces.holes[hole.val]'hole.isLt).cell
          (faces.holes[hole.val]'hole.isLt).member true).matching.forward sheet) := by
  let face := ((neighbors.get hole).get .top).val
  let cell := (faces.regularAt face).cell
  let original := faces.holes[hole.val]'hole.isLt
  have matching : original.cell.box.xLower = cell.box.xLower ∧ original.cell.box.xUpper = cell.box.xUpper ∧
      original.cell.box.yUpper = cell.box.yLower := ((neighbors.get hole).get .top).property
  rewrite [turnCorner_neighbor boundary first .top firstSide .left,
    turnCorner_neighbor boundary first .top firstSide .right]
  have actual := ((refined.moves face).along_horizontal cells.depth cell.box.xLower cell.box.xUpper
    cell.box.yLower _).trans (refined.horizontal_comparison face false sheet)
  have common := edges.horizontal_matching_eq cell original.cell (faces.regularAt face).member original.member
    false true matching.1.symm matching.2.1.symm matching.2.2.symm
  have result := actual.trans (congrArg (fun matching : Fin.Bijection degree.value degree.value =>
    ((cells.get face).comparison.corners true false).target (matching.forward sheet)) common)
  have sameWord : PreparedBoxBoundary.horizontalEdges cells.depth original.cell.box.xLower
      original.cell.box.xUpper original.cell.box.yUpper =
        PreparedBoxBoundary.horizontalEdges cells.depth cell.box.xLower cell.box.xUpper cell.box.yLower := by
    rewrite [matching.1, matching.2.1, matching.2.2]
    rfl
  exact (congrArg (fun word => (Fin.Bijection.along (fun edge => EdgeBank.lookup edge.1 edge.2
    (refined.moves face).entries) word).forward (((cells.get face).comparison.corners false false).target sheet))
      sameWord).trans result

/-- The actual downward right-side word retains the original inverse grid transport and both neighbor corner labels.

Reversing the original vertical word uses the same cached inverse maps.
The retained right neighbor identifies both endpoints with the same grid edge.
-/
private theorem right_grid (boundary : exteriors.HoleBoundary neighbors hole) (first : Fin boundary.keys.length)
    (firstSide : boundary.side first = .right) (sheet : Fin degree.value) :
    let box := (faces.holes[hole.val]'hole.isLt).cell.box
    (Fin.Bijection.along (fun edge => EdgeBank.lookup edge.1 edge.2
      (refined.moves ((neighbors.get hole).get .right).val).entries)
        (PreparedBoxBoundary.reverseEdges
          (PreparedBoxBoundary.verticalEdges cells.depth box.xUpper box.yLower box.yUpper))).forward
            ((boundary.turnCorner first .top).label sheet) =
      (boundary.turnCorner first .bottom).label
        ((edges.vertical (faces.holes[hole.val]'hole.isLt).cell
          (faces.holes[hole.val]'hole.isLt).member true).matching.backward sheet) := by
  let face := ((neighbors.get hole).get .right).val
  let cell := (faces.regularAt face).cell
  let original := faces.holes[hole.val]'hole.isLt
  let step := fun edge : PreparedBoxBoundary.Edge => EdgeBank.lookup edge.1 edge.2 (refined.moves face).entries
  have matching : original.cell.box.yLower = cell.box.yLower ∧ original.cell.box.yUpper = cell.box.yUpper ∧
      original.cell.box.xUpper = cell.box.xLower := ((neighbors.get hole).get .right).property
  rewrite [turnCorner_neighbor boundary first .right firstSide .top,
    turnCorner_neighbor boundary first .right firstSide .bottom]
  have reversed := Fin.Bijection.along_reverse_map step Prod.swap
    (PreparedBoxBoundary.verticalEdges cells.depth cell.box.xLower cell.box.yLower cell.box.yUpper)
    (fun edge _ label => EdgeBank.lookup_opposite edge.1 edge.2 (refined.moves face).entries label)
    (((cells.get face).comparison.corners false true).target sheet)
  have descending := Fin.Bijection.Basic.reverse_same
    ((refined.moves face).along_vertical cells.depth cell.box.xLower cell.box.yLower cell.box.yUpper)
    (((cells.get face).comparison.corners false true).target sheet)
  have actual := reversed.trans (descending.trans (refined.vertical_inverse_comparison face false sheet))
  have common := edges.vertical_matching_eq cell original.cell (faces.regularAt face).member original.member
    false true matching.2.2.symm matching.1.symm matching.2.1.symm
  have result := actual.trans (congrArg (fun matching : Fin.Bijection degree.value degree.value =>
    ((cells.get face).comparison.corners false false).target (matching.backward sheet)) common)
  have sameWord : PreparedBoxBoundary.reverseEdges (PreparedBoxBoundary.verticalEdges cells.depth
      original.cell.box.xUpper original.cell.box.yLower original.cell.box.yUpper) =
        PreparedBoxBoundary.reverseEdges
          (PreparedBoxBoundary.verticalEdges cells.depth cell.box.xLower cell.box.yLower cell.box.yUpper) := by
    rewrite [matching.1, matching.2.1, matching.2.2]
    rfl
  exact (congrArg (fun word => (Fin.Bijection.along step word).forward
    (((cells.get face).comparison.corners false true).target sheet)) sameWord).trans result

/-- The actual leftward bottom-side word retains its original inverse grid transport through the cached corners.

The original reversed horizontal word preserves its actual occurrence
order and inverse action. Both endpoints retain the same bottom neighbor.
-/
private theorem bottom_grid (boundary : exteriors.HoleBoundary neighbors hole) (first : Fin boundary.keys.length)
    (firstSide : boundary.side first = .bottom) (sheet : Fin degree.value) :
    let box := (faces.holes[hole.val]'hole.isLt).cell.box
    (Fin.Bijection.along (fun edge => EdgeBank.lookup edge.1 edge.2
      (refined.moves ((neighbors.get hole).get .bottom).val).entries)
        (PreparedBoxBoundary.reverseEdges
          (PreparedBoxBoundary.horizontalEdges cells.depth box.xLower box.xUpper box.yLower))).forward
            ((boundary.turnCorner first .right).label sheet) =
      (boundary.turnCorner first .left).label
        ((edges.horizontal (faces.holes[hole.val]'hole.isLt).cell
          (faces.holes[hole.val]'hole.isLt).member false).matching.backward sheet) := by
  let face := ((neighbors.get hole).get .bottom).val
  let cell := (faces.regularAt face).cell
  let original := faces.holes[hole.val]'hole.isLt
  let step := fun edge : PreparedBoxBoundary.Edge => EdgeBank.lookup edge.1 edge.2 (refined.moves face).entries
  have matching : original.cell.box.xLower = cell.box.xLower ∧ original.cell.box.xUpper = cell.box.xUpper ∧
      original.cell.box.yLower = cell.box.yUpper := ((neighbors.get hole).get .bottom).property
  rewrite [turnCorner_neighbor boundary first .bottom firstSide .right,
    turnCorner_neighbor boundary first .bottom firstSide .left]
  have reversed := Fin.Bijection.along_reverse_map step Prod.swap
    (PreparedBoxBoundary.horizontalEdges cells.depth cell.box.xLower cell.box.xUpper cell.box.yUpper)
    (fun edge _ label => EdgeBank.lookup_opposite edge.1 edge.2 (refined.moves face).entries label)
    (((cells.get face).comparison.corners true true).target sheet)
  have descending := Fin.Bijection.Basic.reverse_same
    ((refined.moves face).along_horizontal cells.depth cell.box.xLower cell.box.xUpper cell.box.yUpper)
    (((cells.get face).comparison.corners true true).target sheet)
  have actual := reversed.trans (descending.trans (refined.horizontal_inverse_comparison face true sheet))
  have common := edges.horizontal_matching_eq cell original.cell (faces.regularAt face).member original.member
    true false matching.1.symm matching.2.1.symm matching.2.2.symm
  have result := actual.trans (congrArg (fun matching : Fin.Bijection degree.value degree.value =>
    ((cells.get face).comparison.corners false true).target (matching.backward sheet)) common)
  have sameWord : PreparedBoxBoundary.reverseEdges (PreparedBoxBoundary.horizontalEdges cells.depth
      original.cell.box.xLower original.cell.box.xUpper original.cell.box.yLower) =
        PreparedBoxBoundary.reverseEdges
          (PreparedBoxBoundary.horizontalEdges cells.depth cell.box.xLower cell.box.xUpper cell.box.yUpper) := by
    rewrite [matching.1, matching.2.1, matching.2.2]
    rfl
  exact (congrArg (fun word => (Fin.Bijection.along step word).forward
    (((cells.get face).comparison.corners true true).target sheet)) sameWord).trans result

variable {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {continuations : boundary.Continuations identified}

namespace Continuations.Lift

/-- The retained inward return agrees with the original inverse grid-hole boundary through its same anchor corner.

The anchor is the original first inward source's corner at the hole's
lower-left vertex. Both actions retain their original owner banks; the
comparison uses that same stored corner classification on both sides.
-/
@[expose] def GridAgreement (lifted : continuations.Lift) : Prop :=
  ∀ sheet, lifted.matching.forward ((boundary.turnCorner ⟨0, boundary.positive⟩ .bottom).label sheet) =
    (boundary.turnCorner ⟨0, boundary.positive⟩ .bottom).label
      ((edges.boundary (faces.holes[hole.val]'hole.isLt).cell (faces.holes[hole.val]'hole.isLt).member).backward sheet)

/-- The actual complete inward return map intertwines with the inverse of its same original cached grid boundary. -/
theorem grid_agreement (lifted : continuations.Lift) : lifted.GridAgreement := by
  unfold GridAgreement
  intro sheet
  obtain ⟨left, top, right, bottom, upperLeft, upperRight, lowerRight, whole,
    leftKeys, topKeys, rightKeys, bottomKeys, firstSide, upperLeftSide, upperRightSide, lowerRightSide,
    leftPath, topPath, rightPath, bottomPath⟩ := lifted.side_segments
  let first : Fin boundary.keys.length := ⟨0, boundary.positive⟩
  let original := faces.holes[hole.val]'hole.isLt
  let afterLeft := (edges.vertical original.cell original.member false).matching.forward sheet
  let afterTop := (edges.horizontal original.cell original.member true).matching.forward afterLeft
  let afterRight := (edges.vertical original.cell original.member true).matching.backward afterTop
  have leftStep := continuations.side_transport .left leftPath
    (leftKeys.trans (PreparedBoxBoundary.reverseEdges_reverseEdges _).symm)
    (by rewrite [upperLeftSide]; intro equal; cases equal) ((boundary.turnCorner first .bottom).label sheet)
  rewrite [GridSide.edges, PreparedBoxBoundary.reverseEdges_reverseEdges, upperLeftSide] at leftStep
  rewrite [left_grid boundary first firstSide sheet, Corner.unlabel_label] at leftStep
  have topStep := continuations.side_transport .top topPath
    (topKeys.trans (PreparedBoxBoundary.reverseEdges_reverseEdges _).symm)
    (by rewrite [upperRightSide]; intro equal; cases equal) ((boundary.turnCorner upperLeft .left).label afterLeft)
  rewrite [GridSide.edges, PreparedBoxBoundary.reverseEdges_reverseEdges, upperRightSide] at topStep
  rewrite [top_grid boundary upperLeft upperLeftSide afterLeft, Corner.unlabel_label] at topStep
  have rightStep := continuations.side_transport .right rightPath rightKeys
    (by rewrite [lowerRightSide]; intro equal; cases equal) ((boundary.turnCorner upperRight .top).label afterTop)
  rewrite [GridSide.edges, lowerRightSide] at rightStep
  rewrite [right_grid boundary upperRight upperRightSide afterTop, Corner.unlabel_label] at rightStep
  have bottomStep := continuations.side_transport .bottom bottomPath bottomKeys
    (by rewrite [firstSide]; intro equal; cases equal) ((boundary.turnCorner lowerRight .right).label afterRight)
  rewrite [GridSide.edges, firstSide] at bottomStep
  rewrite [bottom_grid boundary lowerRight lowerRightSide afterRight, Corner.unlabel_label] at bottomStep
  rewrite [lifted.matching_eq, whole, Fin.Bijection.along_append, Fin.Bijection.along_append,
    Fin.Bijection.along_append, leftStep, topStep, rightStep, bottomStep, edges.boundary_backward]
  rfl

/-- The actual inward return around every original branch hole is a complete cycle on its original sheet labels.

The retained branch state supplies winding one for its same original
grid-cell boundary. Its automatically constructed cycle transfers through
the inverse orientation and the original anchor-corner classification;
no monodromy or analytic success certificate is supplied.
-/
theorem singleCycle (lifted : continuations.Lift) :
    Fin.Bijection.IsSingleCycle lifted.matching := by
  let original := faces.holes[hole.val]'hole.isLt
  let corner := boundary.turnCorner ⟨0, boundary.positive⟩ .bottom
  let matching := ((cells.get corner.face).comparison.corners corner.right corner.top).matching
  have winding : Winding.Box.Basic.quadrupledBoxWinding curve.polynomial original.cell.box = 4 :=
    (Geometry.Grid.CellBoundary.Cell.boundaryWalk_winding original.cell original.member).symm.trans
      original.boundary_winding
  have cycle := Fin.Bijection.Cycle.IsSingleCycle.reverse
    (edges.boundary_singleCycle original.cell original.member winding)
  apply (cycle.conjugate matching).of_same
  intro sheet
  change corner.label ((edges.boundary original.cell original.member).backward (corner.unlabel sheet)) =
    lifted.matching.forward sheet
  exact (lifted.grid_agreement (corner.unlabel sheet)).symm.trans
    (congrArg lifted.matching.forward (corner.label_unlabel sheet))

namespace Cycle

variable {lifted : continuations.Lift} {base : Fin degree.value}

/-- The retained first-return orbit around an original branch hole contains exactly its original sheet count. -/
theorem orbit_length (cycle : lifted.Cycle base) :
    cycle.orbit.labels.length = degree.value :=
  cycle.orbit.length_eq_of_singleCycle (lifted.singleCycle)

/-- The same actual closed inward word contains one complete original boundary traversal for every original sheet. -/
theorem complete_length (cycle : lifted.Cycle base) :
    cycle.edges.length = degree.value * boundary.keys.length :=
  cycle.length.trans (congrArg (fun count => count * boundary.keys.length) (cycle.orbit_length))

end Cycle

namespace Cycles

variable {lifted : continuations.Lift}

/-- The complete saved inward boundary family of an original branch hole has one actual retained packet. -/
theorem cycles_eq_singleton (family : lifted.Cycles) :
    family.cycles = [family.first] := by
  have original := family.decomposition.components_eq_singleton degree.positive (lifted.singleCycle)
  have stored := family.cycles_eq.trans
    (congrArg (fun components => components.map
      (fun component => (⟨component.1, Cycle.ofOrbit lifted component.2⟩ :
        (base : Fin degree.value) × lifted.Cycle base))) original)
  have selected := (List.Membership.mem_singleton.mp (stored ▸ family.first_mem)).symm
  exact stored.trans (congrArg List.singleton selected)

/-- The same stored inward branch-hole family contains exactly one original closed-word packet. -/
theorem length_eq_one (family : lifted.Cycles) : family.cycles.length = 1 :=
  congrArg List.length (family.cycles_eq_singleton)

/-- Read the unique original branch-hole packet with its exact saved singleton-family certificate.

The result is the original first cached packet. Its closed edge word,
original orbit and starting sheet are reused without another scan,
return-map evaluation or path concatenation.
-/
def only (family : lifted.Cycles) :
    {packet : (base : Fin degree.value) × lifted.Cycle base // family.cycles = [packet]} :=
  ⟨family.first, family.cycles_eq_singleton⟩

end Cycles

end Continuations.Lift

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
