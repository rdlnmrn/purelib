module

import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
public import Purelib.Curves.Superelliptic.Branches.MeshCoords
public import Purelib.Curves.Superelliptic.Branches.Mesh.Sides.Words
public import Purelib.Data.List.Flatten.Index
public import Purelib.Topology.Chain.PathBoundary.BijectionWords
public import Purelib.Data.Fin.Product.Code
import Purelib.Curves.Superelliptic.Branches.MeshBoundary
import Purelib.Curves.Superelliptic.Branches.Mesh.Occurrences
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.RootIsolation.Power.Mesh.Exterior.Words
import Purelib.RootIsolation.Power.Mesh.Exterior.Words.Prefix
import Purelib.RootIsolation.Power.Mesh.Edges
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.Polynomial.Geometry.Grid.Walks.Refinement
import Purelib.Polynomial.Geometry.Grid.Walks.Refinement.Paths
import Purelib.Polynomial.Geometry.Grid.AxisNeighbors
import Purelib.Polynomial.Geometry.Grid.AxisWalks.Steps
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Append
import Purelib.Data.List.Nodup
import Purelib.Data.Nat.Division
import Purelib.Geometry.Rational.Box.Boundary
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.List.Flatten
import Purelib.Data.List.Attach.Words
import Purelib.Data.List.Membership
import Purelib.Data.List.Search
import Purelib.Topology.Chain.PathBoundary.Joins
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Surface.Sewing.VertexSewing
import Init.Data.List.Lemmas

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! Each saved ambient side reads the same native child sources from the
original residual-origin cache. Their original exterior positions and
signed entries form a located word without another geometric lookup. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid (AmbientFrame)
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Power.Bounds
open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes (OrientedEdge EdgeReordering)
open Purelib.Topology.Surface.Sewing
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)

variable {chosenDepth : Nat} {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

namespace Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources

variable {assembly : Incidence meshes} {neighbors : faces.NeighborBank} {sides : sewing.Sides neighbors}
  {prepared : assembly.BoundaryPreparation sides} {frame : AmbientFrame bank.grid}
  {walk : Walks.Walk bank.grid
    (point bank.ambient.xLower bank.ambient.yLower)
    (point bank.ambient.xLower bank.ambient.yLower)}

/-- The actual saved coarse side table follows the original complete closed ambient perimeter.

The zeroth dyadic words are the same oriented coarse edges. The original
frame endpoint intervals identify their exact retained walk; no winding,
permutation count or supplied path certificate is used.
-/
theorem coarse_endpoints (saved : prepared.FrameSources frame walk) :
    PathEndpoints Prod.fst Prod.snd
      (saved.entries.flatMap (fun entry => entry.2.edges 0 entry.1.box))
      (point bank.ambient.xLower bank.ambient.yLower)
      (point bank.ambient.xLower bank.ambient.yLower) := by
  have same := (congrArg (fun entries => entries.flatMap (fun entry => entry.2.edges 0 entry.1.box))
    saved.entries_eq).trans
      (AmbientFrame.boundaryCells_refinedKeys frame 0 saved.endpoints.1 saved.endpoints.2.1
        saved.endpoints.2.2.1 saved.endpoints.2.2.2)
  exact Eq.mpr (congrArg (fun keys => PathEndpoints Prod.fst Prod.snd keys
    (point bank.ambient.xLower bank.ambient.yLower)
    (point bank.ambient.xLower bank.ambient.yLower)) same)
      (frame.boundary.refinedKeys_endpoints 0)

/-- The saved original frame side table has an actual first coarse occurrence.

The original left and bottom endpoint intervals give a member of the
bottom block. This uses the same stored endpoint payloads and the exact
saved table equality, without a separate cell search or nonempty premise.
-/
theorem entries_positive (saved : prepared.FrameSources frame walk) : 0 < saved.entries.length := by
  let entry : ClearGrid.Cell curve.polynomial bank.ambient × GridSide :=
    (⟨saved.endpoints.1.interval, saved.endpoints.2.2.1.interval⟩, .bottom)
  have original : entry ∈ AmbientFrame.boundaryCells saved.endpoints.1 saved.endpoints.2.1
      saved.endpoints.2.2.1 saved.endpoints.2.2.2 :=
    Membership.mem_append.mpr (.inl (Map.mem_map.mpr
      ⟨saved.endpoints.1.interval, saved.endpoints.1.member, rfl⟩))
  have member : entry ∈ saved.entries :=
    Eq.mpr (congrArg (fun entries => entry ∈ entries) saved.entries_eq) original
  exact List.length_pos_of_mem member

/-- The saved ordered sources and native signed keys have the same original extent. -/
theorem positions_length (saved : prepared.FrameSources frame walk) :
    saved.positions.length = saved.keys.length :=
  (Map.length_map (fun source => (prepared.origins.get source).occurrence.key) saved.positions).symm.trans
    (congrArg List.length saved.positions_keys)

/-- Locate one native child in the same saved global key word by its original row and paid width.

The width is a retained scalar argument. The row-major product coordinate
reads the existing native key cache; the dyadic side lists occur only in
the erased bound proof and are not materialized by this operation.
-/
@[expose] def nativeIndex (saved : prepared.FrameSources frame walk) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width) :
    Fin saved.keys.length :=
  ⟨row.val * width + child.val,
    Nat.lt_of_lt_of_eq
      (Flatten.flatMap_index_lt saved.entries
        (fun entry => entry.2.edges chosenDepth entry.1.box) width
        (fun entry _member => (entry.2.edges_length chosenDepth entry.1.box).trans width_eq.symm) row child)
      (congrArg List.length saved.keys_eq).symm⟩

/-- The native child index keeps its original row-major scalar coordinate. -/
theorem nativeIndex_val (saved : prepared.FrameSources frame walk) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width) :
    (saved.nativeIndex width width_eq row child).val = row.val * width + child.val := rfl

/-- The same native child bounds its original position in the saved ordered source list. -/
@[expose] def sourceIndex (saved : prepared.FrameSources frame walk) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width) :
    Fin saved.positions.length :=
  let index := saved.nativeIndex width width_eq row child
  ⟨index.val, index.isLt.trans_eq saved.positions_length.symm⟩

/-- Read the actual original residual position at the same retained native child. -/
@[expose] def sourceAt (saved : prepared.FrameSources frame walk) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width) :
    Fin assembly.triangulation.boundary.length :=
  let index := saved.sourceIndex width width_eq row child
  saved.positions[index.val]'index.isLt

/-- Read the same complete signed occurrence already stored at that original residual position. -/
@[expose] def occurrenceAt (saved : prepared.FrameSources frame walk) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width) :
    exteriors.Occurrence :=
  (prepared.origins.get (saved.sourceAt width width_eq row child)).occurrence

/-- The cached occurrence reads the same stored global key at its original native product coordinate. -/
theorem occurrenceAt_key (saved : prepared.FrameSources frame walk) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width) :
    (saved.occurrenceAt width width_eq row child).key =
      saved.keys[(saved.nativeIndex width width_eq row child).val]'
        (saved.nativeIndex width width_eq row child).isLt := by
  let read := fun source => (prepared.origins.get source).occurrence.key
  let index := saved.sourceIndex width width_eq row child
  have mappedBound : index.val < (saved.positions.map read).length :=
    index.isLt.trans_eq (Map.length_map read saved.positions).symm
  have source := Map.getElem_map read saved.positions index.val index.isLt mappedBound
  have key := getElem_congr saved.positions_keys (Eq.refl index.val) mappedBound
  exact source.symm.trans key

/-- A saved global native key is the exact original child of its same retained coarse side. -/
theorem nativeIndex_key (saved : prepared.FrameSources frame walk) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width) :
    saved.keys[(saved.nativeIndex width width_eq row child).val]'
        (saved.nativeIndex width width_eq row child).isLt =
      ((saved.entries[row.val]'row.isLt).2.edges chosenDepth
        (saved.entries[row.val]'row.isLt).1.box)[child.val]'(child.isLt.trans_eq (width_eq.trans
          ((saved.entries[row.val]'row.isLt).2.edges_length chosenDepth
            (saved.entries[row.val]'row.isLt).1.box).symm)) := by
  have lengthAt := fun entry (_member : entry ∈ saved.entries) =>
    (entry.2.edges_length chosenDepth entry.1.box).trans width_eq.symm
  let index := saved.nativeIndex width width_eq row child
  have flatBound : index.val < (saved.entries.flatMap
      (fun entry => entry.2.edges chosenDepth entry.1.box)).length :=
    index.isLt.trans_eq (congrArg List.length saved.keys_eq)
  exact (getElem_congr saved.keys_eq (Eq.refl index.val) index.isLt).trans
    (Flatten.getElem_flatMap_uniform saved.entries
      (fun entry => entry.2.edges chosenDepth entry.1.box) width lengthAt
      row.val row.isLt child.val child.isLt flatBound)

/-- The original signed source at a native child belongs to the same saved coarse side word. -/
theorem occurrenceAt_member (saved : prepared.FrameSources frame walk) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width) :
    (saved.occurrenceAt width width_eq row child).key ∈
      (saved.entries[row.val]'row.isLt).2.edges chosenDepth (saved.entries[row.val]'row.isLt).1.box := by
  have same := (saved.occurrenceAt_key width width_eq row child).trans
    (saved.nativeIndex_key width width_eq row child)
  exact Eq.mpr (congrArg (fun key => key ∈
    (saved.entries[row.val]'row.isLt).2.edges chosenDepth (saved.entries[row.val]'row.isLt).1.box) same)
      (List.getElem_mem (child.isLt.trans_eq (width_eq.trans
        ((saved.entries[row.val]'row.isLt).2.edges_length chosenDepth
          (saved.entries[row.val]'row.isLt).1.box).symm)))

/-- An original bounded coarse bottom occurrence ending at the retained ambient bottom-right corner. -/
abbrev BottomRightRow (saved : prepared.FrameSources frame walk) :=
  {row : Fin saved.entries.length // (saved.entries[row.val]'row.isLt).2 = .bottom ∧
    (saved.entries[row.val]'row.isLt).2.finish (saved.entries[row.val]'row.isLt).1.box =
      (⟨bank.ambient.xUpper, bank.ambient.yLower⟩ : Canonical)}

/-- Locate that same bottom-right occurrence in the actual saved coarse table.

The retained right and bottom endpoint intervals supply the original
entry. The finite selector returns its bounded stored position together
with its oriented finish, without constructing another cell or key word.
-/
def locateBottomRight (saved : prepared.FrameSources frame walk) : saved.BottomRightRow := by
  let entry : ClearGrid.Cell curve.polynomial bank.ambient × GridSide :=
    (⟨saved.endpoints.2.1.interval, saved.endpoints.2.2.1.interval⟩, .bottom)
  have original : entry ∈ AmbientFrame.boundaryCells saved.endpoints.1 saved.endpoints.2.1
      saved.endpoints.2.2.1 saved.endpoints.2.2.2 :=
    Membership.mem_append.mpr (.inl (Map.mem_map.mpr
      ⟨saved.endpoints.2.1.interval, saved.endpoints.2.1.member, rfl⟩))
  have member : entry ∈ saved.entries :=
    Eq.mpr (congrArg (fun entries => entry ∈ entries) saved.entries_eq) original
  have endpoint : entry.2.finish entry.1.box =
      (⟨bank.ambient.xUpper, bank.ambient.yLower⟩ : Canonical) :=
    congrArg₂ Canonical.mk saved.endpoints.2.1.endpoint_eq saved.endpoints.2.2.1.endpoint_eq
  exact Search.selectIndex (fun entry : ClearGrid.Cell curve.polynomial bank.ambient × GridSide =>
    entry.2 = .bottom ∧ entry.2.finish entry.1.box =
      (⟨bank.ambient.xUpper, bank.ambient.yLower⟩ : Canonical)) saved.entries ⟨entry, member, rfl, endpoint⟩

/-- The retained bottom-right row is the last original row of the bottom block.

The saved table begins with the original horizontal interval bank. The
axis walk identifies its last interval, while endpoint uniqueness and the
table's no-duplicates law identify the supplied bottom-right occurrence.
-/
theorem BottomRightRow.last_bottom {saved : prepared.FrameSources frame walk} (row : saved.BottomRightRow) :
    row.val.val + 1 = bank.grid.xIntervals.length := by
  let horizontal := bank.grid.xIntervals
  let bottom := saved.endpoints.2.2.1
  let right := saved.endpoints.2.1
  let makeBottom := fun interval =>
    ((⟨interval, bottom.interval⟩ : ClearGrid.Cell curve.polynomial bank.ambient), GridSide.bottom)
  let rest := bank.grid.yIntervals.map (fun interval =>
      ((⟨right.interval, interval⟩ : ClearGrid.Cell curve.polynomial bank.ambient), GridSide.right)) ++
    (horizontal.reverse.map (fun interval =>
      ((⟨interval, saved.endpoints.2.2.2.interval⟩ : ClearGrid.Cell curve.polynomial bank.ambient),
        GridSide.top)) ++
      bank.grid.yIntervals.reverse.map (fun interval =>
        ((⟨saved.endpoints.1.interval, interval⟩ : ClearGrid.Cell curve.polynomial bank.ambient), GridSide.left)))
  have entriesRead : saved.entries = horizontal.map makeBottom ++ rest := saved.entries_eq
  have horizontalPositive : 0 < horizontal.length := List.length_pos_of_mem saved.endpoints.1.member
  let lastIndex : Fin horizontal.length :=
    ⟨horizontal.length - 1, Nat.sub_lt horizontalPositive (by decide : 0 < 1)⟩
  let axis := frame.axes.x
  let coordinates := fun (interval : ClearGrid.Interval
      (ClearGrid.VerticalLine.coordinate (polynomial := curve.polynomial) (ambient := bank.ambient))) =>
    (interval.lower.coordinate, interval.upper.coordinate)
  have axisRead : axis.edges = horizontal := frame.axes.x_edges
  have edgeBound : lastIndex.val < axis.edges.length :=
    lastIndex.isLt.trans_eq (congrArg List.length axisRead).symm
  have stepsBound : lastIndex.val < axis.steps.length :=
    edgeBound.trans_eq (Map.length_map coordinates axis.edges).symm
  let stepIndex : Fin axis.steps.length := ⟨lastIndex.val, stepsBound⟩
  have finalIndex : stepIndex.val + 1 = axis.steps.length :=
    (Nat.sub_add_cancel (Nat.succ_le_of_lt horizontalPositive)).trans
      ((congrArg List.length axisRead).symm.trans (Map.length_map coordinates axis.edges).symm)
  have finalCoordinate := axis.steps_path.get_last stepIndex finalIndex
  have stepRead : axis.steps[stepIndex.val]'stepIndex.isLt =
      coordinates (horizontal[lastIndex.val]'lastIndex.isLt) :=
    (Map.getElem_map coordinates axis.edges lastIndex.val edgeBound stepsBound).trans
      (congrArg coordinates (getElem_congr axisRead rfl edgeBound))
  have upperRead : (horizontal[lastIndex.val]'lastIndex.isLt).upper.coordinate = bank.ambient.xUpper :=
    (congrArg Prod.snd stepRead).symm.trans finalCoordinate
  have intervalRead : horizontal[lastIndex.val]'lastIndex.isLt = right.interval :=
    AxisNeighbors.eq_of_upper bank.grid.vertical_ordered (List.getElem_mem lastIndex.isLt) right.member
      (upperRead.trans right.endpoint_eq.symm)
  have bottomBound : lastIndex.val < (horizontal.map makeBottom).length :=
    lastIndex.isLt.trans_eq (Map.length_map makeBottom horizontal).symm
  have entriesBound : lastIndex.val < saved.entries.length := by
    rewrite [entriesRead, Append.length_append]
    exact Nat.lt_of_lt_of_le bottomBound (Nat.le_add_right _ _)
  have lastEntry : saved.entries[lastIndex.val]'entriesBound = makeBottom right.interval := by
    have read := (getElem_congr entriesRead rfl entriesBound).trans
      (Append.getElem_append_left (horizontal.map makeBottom) rest lastIndex.val bottomBound _)
    exact read.trans ((Map.getElem_map makeBottom horizontal lastIndex.val lastIndex.isLt bottomBound).trans
      (congrArg makeBottom intervalRead))
  let actual := saved.entries[row.val.val]'row.val.isLt
  have actualMember : actual ∈ AmbientFrame.boundaryCells saved.endpoints.1 saved.endpoints.2.1
      saved.endpoints.2.2.1 saved.endpoints.2.2.2 :=
    Eq.mp (congrArg (fun entries => actual ∈ entries) saved.entries_eq) (List.getElem_mem row.val.isLt)
  have exterior := (AmbientFrame.mem_boundaryCells saved.endpoints.1 saved.endpoints.2.1
    saved.endpoints.2.2.1 saved.endpoints.2.2.2 actual).mp actualMember
  have intervals := CellBoundary.Cell.intervals_mem actual.1 exterior.1
  have lowerRead : actual.1.vertical.lower.coordinate = bank.ambient.yLower := by
    have side := exterior.2
    rewrite [row.property.1] at side
    exact side
  have upperActual : actual.1.horizontal.upper.coordinate = bank.ambient.xUpper := by
    have finish := congrArg Canonical.re row.property.2
    rewrite [row.property.1] at finish
    exact finish
  have verticalRead : actual.1.vertical = bottom.interval :=
    AxisNeighbors.eq_of_lower bank.grid.horizontal_ordered intervals.2 bottom.member
      (lowerRead.trans bottom.endpoint_eq.symm)
  have horizontalRead : actual.1.horizontal = right.interval :=
    AxisNeighbors.eq_of_upper bank.grid.vertical_ordered intervals.1 right.member
      (upperActual.trans right.endpoint_eq.symm)
  have actualRead : actual = makeBottom right.interval := by
    have cellRead (cell : ClearGrid.Cell curve.polynomial bank.ambient) :
        cell = ⟨cell.horizontal, cell.vertical⟩ := by
      cases cell
      rfl
    exact Prod.ext ((cellRead actual.1).trans (congrArg₂
      (fun horizontal vertical => (⟨horizontal, vertical⟩ : ClearGrid.Cell curve.polynomial bank.ambient))
      horizontalRead verticalRead)) row.property.1
  have sameIndex : row.val.val = lastIndex.val :=
    Nodup.getElem_index_injective saved.entries_nodup row.val.isLt entriesBound
      (actualRead.trans lastEntry.symm)
  exact (congrArg (fun value : Nat => value + 1) sameIndex).trans
    (Nat.sub_add_cancel (Nat.succ_le_of_lt horizontalPositive))

namespace BottomRightRow

variable {saved : prepared.FrameSources frame walk}

/-- Read the final native child of the same retained bottom-right coarse row.

The width is supplied as an already retained value. Only its scalar last
index is computed; the original sourceIndex reads the same saved native
position without preparing a cell, occurrence or root cache.
-/
@[expose] def source (row : saved.BottomRightRow) (width : Nat) (width_eq : width = 2 ^ chosenDepth) :
    Fin saved.positions.length :=
  saved.sourceIndex width width_eq row.val
    ⟨width - 1, Nat.sub_lt (width_eq.symm ▸ Nat.two_pow_pos chosenDepth) (by decide : 0 < 1)⟩

/-- The same actual final-child source retains its original row-major coordinate. -/
theorem source_val (row : saved.BottomRightRow) (width : Nat) (width_eq : width = 2 ^ chosenDepth) :
    (row.source width width_eq).val = row.val.val * width + (width - 1) := rfl

/-- The retained final child is the last index in the complete native bottom prefix. -/
theorem source_prefix_last (row : saved.BottomRightRow) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) :
    (row.source width width_eq).val + 1 = width * bank.grid.xIntervals.length := by
  have positive : 0 < width := width_eq.symm ▸ Nat.two_pow_pos chosenDepth
  calc
    (row.source width width_eq).val + 1 = row.val.val * width + ((width - 1) + 1) := by
      rewrite [row.source_val, Nat.add_assoc]
      rfl
    _ = row.val.val * width + width := by
      rewrite [Nat.sub_add_cancel (Nat.succ_le_of_lt positive)]
      rfl
    _ = width * (row.val.val + 1) := by
      rewrite [Nat.mul_succ, Nat.mul_comm row.val.val width]
      rfl
    _ = width * bank.grid.xIntervals.length := congrArg (width * ·) row.last_bottom

/-- The complete native bottom prefix lies within the original saved position table. -/
theorem prefix_length_le (row : saved.BottomRightRow) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) :
    width * bank.grid.xIntervals.length ≤ saved.positions.length :=
  Eq.mp (congrArg (fun count => count ≤ saved.positions.length) (row.source_prefix_last width width_eq))
    (Nat.succ_le_of_lt (row.source width width_eq).isLt)

/-- The original signed key of that same final child finishes at the retained ambient bottom-right corner. -/
theorem key_finish (row : saved.BottomRightRow) (width : Nat) (width_eq : width = 2 ^ chosenDepth) :
    (saved.keys[(row.source width width_eq).val]'
      ((row.source width width_eq).isLt.trans_eq saved.positions_length)).2 =
        (⟨bank.ambient.xUpper, bank.ambient.yLower⟩ : Canonical) := by
  have positive : 0 < width := width_eq.symm ▸ Nat.two_pow_pos chosenDepth
  let child : Fin width := ⟨width - 1, Nat.sub_lt positive (by decide : 0 < 1)⟩
  let coarse := saved.entries[row.val.val]'row.val.isLt
  have childBound : child.val < (coarse.2.edges chosenDepth coarse.1.box).length :=
    child.isLt.trans_eq (width_eq.trans (coarse.2.edges_length chosenDepth coarse.1.box).symm)
  have last : child.val + 1 = (coarse.2.edges chosenDepth coarse.1.box).length :=
    (Nat.sub_add_cancel (Nat.succ_le_of_lt positive)).trans
      (width_eq.trans (coarse.2.edges_length chosenDepth coarse.1.box).symm)
  have endpoint := (coarse.2.edges_endpoints chosenDepth coarse.1.box).get_last ⟨child.val, childBound⟩ last
  exact (congrArg Prod.snd (saved.nativeIndex_key width width_eq row.val child)).trans
    (endpoint.trans row.property.2)

end BottomRightRow

/-- The actual cached source belongs to the same ordinary face selected for its saved ambient side.

Only the proof uses coordinate occurrence uniqueness. A proof-local
original key locator supplies a comparison occurrence in the selected
face, while the numerical source remains the already retained origin.
-/
theorem occurrenceAt_face (saved : prepared.FrameSources frame walk) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length)
    (regular : {face : Fin faces.regulars.length //
      (faces.regularAt face).cell = (saved.entries[row.val]'row.isLt).1}) (child : Fin width) :
    (saved.occurrenceAt width width_eq row child).face = regular.val := by
  let occurrence := saved.occurrenceAt width width_eq row child
  let entry := saved.entries[row.val]'row.isLt
  have inCell := entry.2.edges_mem_boundary chosenDepth entry.1.box
    (saved.occurrenceAt_member width width_eq row child)
  have boundary : occurrence.key ∈
      PreparedBoxBoundary.boundaryEdges chosenDepth (faces.regularAt regular.val).cell.box :=
    Eq.mpr (congrArg (fun cell => occurrence.key ∈ PreparedBoxBoundary.boundaryEdges chosenDepth cell.box)
      regular.property) inCell
  let compared := Occurrence.atKey exteriors regular.val occurrence.key boundary
  exact (occurrence.face_eq_of_key compared.val compared.property.2.symm).trans compared.property.1

/-- Copy the same actual native block values without regenerating its dyadic side word. -/
@[expose] def nativeWord (saved : prepared.FrameSources frame walk) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) : List PreparedBoxBoundary.Edge :=
  List.ofFn fun child : Fin width =>
    saved.keys[(saved.nativeIndex width width_eq row child).val]'
      (saved.nativeIndex width width_eq row child).isLt

/-- The copied block is the exact original side word, retaining every signed child in its native order. -/
theorem nativeWord_eq (saved : prepared.FrameSources frame walk) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) :
    saved.nativeWord width width_eq row =
      (saved.entries[row.val]'row.isLt).2.edges chosenDepth (saved.entries[row.val]'row.isLt).1.box := by
  let original := (saved.entries[row.val]'row.isLt).2.edges chosenDepth (saved.entries[row.val]'row.isLt).1.box
  have length : width = original.length := width_eq.trans
    ((saved.entries[row.val]'row.isLt).2.edges_length chosenDepth (saved.entries[row.val]'row.isLt).1.box).symm
  have table := OfFn.Basic.ofFn_congr_size length
    (fun child : Fin width => saved.keys[(saved.nativeIndex width width_eq row child).val]'
      (saved.nativeIndex width width_eq row child).isLt)
    (fun child : Fin original.length => original[child.val]'child.isLt)
    (fun first last same => (saved.nativeIndex_key width width_eq row first).trans
      (getElem_congr (Eq.refl original) same (first.isLt.trans_eq length)))
  exact table.trans (OfFn.Basic.ofFn_getElem original)

/-- Transport only the retained occurrence tail to its same proven original face. -/
private def payloadAt (occurrence : exteriors.Occurrence) (face : Fin faces.regulars.length)
    (same : occurrence.face = face) :
    (position : Fin (exteriors.get face).entries.length) ×
      {selected : EdgeBank.Entry (refined.mesh face).vertices × Bool //
        selected = (exteriors.get face).entryAt position} :=
  Eq.ndrec (motive := fun face =>
    (position : Fin (exteriors.get face).entries.length) ×
      {selected : EdgeBank.Entry (refined.mesh face).vertices × Bool //
        selected = (exteriors.get face).entryAt position}) occurrence.2 same

/-- The transported tail reconstructs the identical complete original signed occurrence. -/
private theorem payloadAt_source (occurrence : exteriors.Occurrence) (face : Fin faces.regulars.length)
    (same : occurrence.face = face) :
    Occurrence.ofIndex exteriors face (payloadAt occurrence face same).1 = occurrence := by
  rcases occurrence with ⟨original, position, selected, stored⟩
  change original = face at same
  cases same
  cases stored
  rfl

/-- A saved native block and its same original bounded exterior positions and signed payloads.

The key list is numerical data read from the original global cache. The
located word retains its original face and a pointwise identity to every
stored residual occurrence, so subsequent lifting needs no new lookup.
-/
@[expose] def Word (saved : prepared.FrameSources frame walk) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length)
    (regular : {face : Fin faces.regulars.length //
      (faces.regularAt face).cell = (saved.entries[row.val]'row.isLt).1}) : Type 1 :=
  (keys : {value : List PreparedBoxBoundary.Edge // value = saved.nativeWord width width_eq row}) ×
    {located : EdgeBank.Exterior.LocatedWord (exteriors.get regular.val) keys.val //
      located.1.length = width ∧ ∀ (child : Fin width) (bound : child.val < located.1.length),
        Occurrence.ofIndex exteriors regular.val (located.1[child.val]'bound) =
          saved.occurrenceAt width width_eq row child}

/-- Retain one native side's existing sources and entries without repeating exterior key search.

Each original origin is read once into a structural payload table. The
position and signed-entry lists then read that same table; the native key
list reads only the stored global cache. All face and source comparisons
are erased proofs about these unchanged values.
-/
def prepareWord (saved : prepared.FrameSources frame walk) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length)
    (regular : {face : Fin faces.regulars.length //
      (faces.regularAt face).cell = (saved.entries[row.val]'row.isLt).1}) :
    saved.Word width width_eq row regular := by
  let table := Data.Vector.Basic.vectorOfFn (n := width) fun child =>
    payloadAt (saved.occurrenceAt width width_eq row child) regular.val
      (saved.occurrenceAt_face width width_eq row regular child)
  let positions := List.ofFn fun child : Fin width => (table child).1
  let entries := List.ofFn fun child : Fin width => (table child).2.val
  let keys := saved.nativeWord width width_eq row
  have retained (child : Fin width) : Occurrence.ofIndex exteriors regular.val (table child).1 =
      saved.occurrenceAt width width_eq row child := by
    have read := Data.Vector.Basic.vectorOfFn_apply
      (fun child : Fin width => payloadAt (saved.occurrenceAt width width_eq row child) regular.val
        (saved.occurrenceAt_face width width_eq row regular child)) child
    have position := congrArg
      (fun payload : (position : Fin (exteriors.get regular.val).entries.length) ×
        {selected : EdgeBank.Entry (refined.mesh regular.val).vertices × Bool //
          selected = (exteriors.get regular.val).entryAt position} => payload.1) read
    exact (congrArg (Occurrence.ofIndex exteriors regular.val) position).trans (payloadAt_source _ _ _)
  have entryRead : entries = positions.map (exteriors.get regular.val).entryAt :=
    (OfFn.Basic.ofFn_congr (fun child => (table child).2.property)).trans
      (OfFn.Basic.map_ofFn (function := fun child : Fin width => (table child).1)
        (transform := (exteriors.get regular.val).entryAt)).symm
  have keyRead : entries.map (fun selected => EdgeBank.signedKey selected.1 selected.2) = keys := by
    have mapped := OfFn.Basic.map_ofFn (function := fun child : Fin width => (table child).2.val)
      (transform := fun selected => EdgeBank.signedKey selected.1 selected.2)
    refine mapped.trans (OfFn.Basic.ofFn_congr ?_)
    intro child
    have original := congrArg (fun selected => EdgeBank.signedKey selected.1 selected.2) (table child).2.property
    exact original.trans ((congrArg Occurrence.key (retained child)).trans
      (saved.occurrenceAt_key width width_eq row child))
  let located : EdgeBank.Exterior.LocatedWord (exteriors.get regular.val) keys :=
    ⟨positions, entries, entryRead, keyRead⟩
  refine ⟨⟨keys, rfl⟩, located, OfFn.Basic.length_ofFn, ?_⟩
  intro child bound
  exact (congrArg (Occurrence.ofIndex exteriors regular.val)
    (OfFn.Basic.getElem_ofFn (fun child : Fin width => (table child).1) child bound)).trans (retained child)

/-- Prepare every native side from the same retained ordinary-face table and original source caches.

The supplied face table is numerical data, normally bound once by the
original `prepareSides`. Each callback reads its stored face once and
materializes one native word without rebuilding the face selector.
-/
def prepareWords (saved : prepared.FrameSources frame walk) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth)
    (regulars : Data.Vector.DependentVector (fun row : Fin saved.entries.length =>
      {face : Fin faces.regulars.length //
        (faces.regularAt face).cell = (saved.entries[row.val]'row.isLt).1})) :
    Data.Vector.DependentVector (fun row : Fin saved.entries.length =>
      saved.Word width width_eq row (regulars.get row)) :=
  Data.Vector.DependentVector.ofFn (size := saved.entries.length) fun row =>
    let regular := regulars.get row
    saved.prepareWord width width_eq row regular

/-- The original coarse side actions retained in their same saved occurrence order.

Every list entry is the same original grid-side matching of its selected
ordinary face. The list itself is a numerical cache and its defining
ordered-table equality is erased evidence, not a new matching owner.
-/
@[expose] def Actions (saved : prepared.FrameSources frame walk)
    (regulars : Data.Vector.DependentVector (fun row : Fin saved.entries.length =>
      {face : Fin faces.regulars.length //
        (faces.regularAt face).cell = (saved.entries[row.val]'row.isLt).1})) : Type :=
  {values : List (Fin.Bijection degree.value degree.value) // values = List.ofFn
    (fun row : Fin saved.entries.length => Side.matching refined (regulars.get row).val
      (saved.entries[row.val]'row.isLt).2)}

/-- Read and retain each same original coarse side matching once before prefix or sheet callbacks. -/
def prepareActions (saved : prepared.FrameSources frame walk)
    (regulars : Data.Vector.DependentVector (fun row : Fin saved.entries.length =>
      {face : Fin faces.regulars.length //
        (faces.regularAt face).cell = (saved.entries[row.val]'row.isLt).1})) : saved.Actions regulars :=
  let values := List.ofFn fun row : Fin saved.entries.length =>
    let regular := regulars.get row
    Side.matching refined regular.val (saved.entries[row.val]'row.isLt).2
  ⟨values, rfl⟩

namespace Actions

variable {saved : prepared.FrameSources frame walk}
  {regulars : Data.Vector.DependentVector (fun row : Fin saved.entries.length =>
    {face : Fin faces.regulars.length //
      (faces.regularAt face).cell = (saved.entries[row.val]'row.isLt).1})}

/-- Read the same stored original matching list without querying the grid bank again. -/
@[expose] def values (actions : saved.Actions regulars) : List (Fin.Bijection degree.value degree.value) := actions.val

/-- The matching list is the original ordered table on the same supplied face cache. -/
theorem values_eq (actions : saved.Actions regulars) :
    actions.values = List.ofFn (fun row : Fin saved.entries.length =>
      Side.matching refined (regulars.get row).val (saved.entries[row.val]'row.isLt).2) := actions.property

/-- The retained action cache has one entry per same original coarse side occurrence. -/
theorem length (actions : saved.Actions regulars) : actions.values.length = saved.entries.length :=
  (congrArg List.length actions.values_eq).trans OfFn.Basic.length_ofFn

/-- The original row-index spine reads exactly the same retained coarse action list. -/
private theorem row_table (actions : saved.Actions regulars) :
    (List.ofFn fun row : Fin saved.entries.length => row).map
      (fun row => Side.matching refined (regulars.get row).val (saved.entries[row.val]'row.isLt).2) =
      actions.values := OfFn.Basic.map_ofFn.trans actions.values_eq.symm

/-- A strict original row prefix has the same action as the corresponding stored coarse prefix. -/
theorem prefix_forward (actions : saved.Actions regulars) (steps : Nat) (sheet : Fin degree.value) :
    (Fin.Bijection.along
      (fun row => Side.matching refined (regulars.get row).val (saved.entries[row.val]'row.isLt).2)
      ((List.ofFn fun row : Fin saved.entries.length => row).take steps)).forward sheet =
      (Fin.Bijection.along id (actions.values.take steps)).forward sheet := by
  let step := fun row : Fin saved.entries.length =>
    Side.matching refined (regulars.get row).val (saved.entries[row.val]'row.isLt).2
  have shape := (Map.map_take step (List.ofFn fun row : Fin saved.entries.length => row) steps).trans
    (congrArg (fun values => values.take steps) actions.row_table)
  exact (Fin.Bijection.along_map id step _ sheet).symm.trans
    (congrArg (fun values => (Fin.Bijection.along id values).forward sheet) shape)

/-- The complete original row-index action equals the same retained coarse return fold. -/
theorem rows_forward (actions : saved.Actions regulars) (sheet : Fin degree.value) :
    (Fin.Bijection.along
      (fun row => Side.matching refined (regulars.get row).val (saved.entries[row.val]'row.isLt).2)
      (List.ofFn fun row : Fin saved.entries.length => row)).forward sheet =
      (Fin.Bijection.along id actions.values).forward sheet :=
  (Fin.Bijection.along_map id
    (fun row => Side.matching refined (regulars.get row).val (saved.entries[row.val]'row.isLt).2)
      (List.ofFn fun row : Fin saved.entries.length => row) sheet).symm.trans
        (congrArg (fun values => (Fin.Bijection.along id values).forward sheet) actions.row_table)

/-- The actual cached coarse fold is the same original ambient walk's complete sheet action.

The original face equality transports only each fixed side-matching
value. Exact attached-list readbacks retain the entire saved coarse
order, then the original frame theorem supplies its actual grid walk.
No correspondence, return or analytic certificate is an input.
-/
theorem along (actions : saved.Actions regulars) (sheet : Fin degree.value) :
    (Fin.Bijection.along id actions.values).forward sheet = (edges.along frame.boundary).forward sheet := by
  let valid := fun entry (member : entry ∈ saved.entries) => ((saved.mem_entries entry).mp member).1
  let step := fun entry : {value : ClearGrid.Cell curve.polynomial bank.ambient × GridSide //
      value.1 ∈ bank.grid.cells} => edges.sideMatching entry.val.1 entry.property entry.val.2
  let attached := saved.entries.attachWith (fun entry => entry.1 ∈ bank.grid.cells) valid
  have table := (congrArg (List.map step) (attachWith_ofFn saved.entries valid)).trans
    (OfFn.Basic.map_ofFn (function := fun row : Fin saved.entries.length =>
      ⟨saved.entries[row.val]'row.isLt, valid _ (List.getElem_mem row.isLt)⟩)
      (transform := step))
  have entries : actions.values = attached.map step := by
    refine actions.values_eq.trans ((OfFn.Basic.ofFn_congr ?_).trans table.symm)
    intro row
    exact edges.sideMatching_congr (regulars.get row).property
      (faces.regularAt (regulars.get row).val).member (valid _ (List.getElem_mem row.isLt))
      (saved.entries[row.val]'row.isLt).2
  have original := attachWith_congr saved.entries_eq valid
    (fun entry member => ((AmbientFrame.mem_boundaryCells saved.endpoints.1 saved.endpoints.2.1
      saved.endpoints.2.2.1 saved.endpoints.2.2.2 entry).mp member).1)
  exact (congrArg (fun values => (Fin.Bijection.along id values).forward sheet) entries).trans
    ((Fin.Bijection.along_map id step attached sheet).trans
      ((congrArg (fun values => (Fin.Bijection.along step values).forward sheet) original).trans
        (edges.frame_along frame saved.endpoints.1 saved.endpoints.2.1
          saved.endpoints.2.2.1 saved.endpoints.2.2.2 sheet)))

end Actions

/-- Actual coarse prefixes, the same complete return and its original full component decomposition.

The three numerical values are stored before sheet-word callbacks. The
return's exact action-list equation and same-original-walk law are erased
readbacks; all first-return components belong to this stored return value.
-/
@[expose] def Prefixes {saved : prepared.FrameSources frame walk}
    {regulars : Data.Vector.DependentVector (fun row : Fin saved.entries.length =>
      {face : Fin faces.regulars.length //
        (faces.regularAt face).cell = (saved.entries[row.val]'row.isLt).1})}
    (actions : saved.Actions regulars) : Type :=
  (_incoming : Fin.Bijection.Prefixes id (Fin.Bijection.identity degree.value) actions.values) ×
    (returned : {value : Fin.Bijection degree.value degree.value //
      value = Fin.Bijection.along id actions.values ∧ value.Same (edges.along frame.boundary)}) ×
      returned.val.CompleteDecomposition

namespace Actions

/-- Prepare the actual ordered prefixes and all return components once from the same stored matching list. -/
def preparePrefixes {saved : prepared.FrameSources frame walk}
    {regulars : Data.Vector.DependentVector (fun row : Fin saved.entries.length =>
      {face : Fin faces.regulars.length //
        (faces.regularAt face).cell = (saved.entries[row.val]'row.isLt).1})}
    (actions : saved.Actions regulars) : Prefixes actions :=
  let incoming := Fin.Bijection.prefixes id (Fin.Bijection.identity degree.value) actions.values
  let returned := Fin.Bijection.along id actions.values
  let components := Fin.Bijection.CompleteDecomposition.ofBijection returned
  ⟨incoming, ⟨returned, rfl, actions.along⟩, components⟩

end Actions

namespace Prefixes

variable {saved : prepared.FrameSources frame walk}
  {regulars : Data.Vector.DependentVector (fun row : Fin saved.entries.length =>
    {face : Fin faces.regulars.length //
      (faces.regularAt face).cell = (saved.entries[row.val]'row.isLt).1})}
  {actions : saved.Actions regulars}

/-- Read the same stored coarse prefix table. -/
@[expose] def incoming (table : Prefixes actions) :
    Fin.Bijection.Prefixes id (Fin.Bijection.identity degree.value) actions.values := table.1

/-- Read the same stored complete return without composing its actions again. -/
@[expose] def returned (table : Prefixes actions) : Fin.Bijection degree.value degree.value := table.2.1.val

/-- The same stored return is the actual original perimeter action at every original sheet. -/
theorem returned_same (table : Prefixes actions) : table.returned.Same (edges.along frame.boundary) :=
  table.2.1.property.2

/-- The same cached return reads the complete original stored coarse action at each sheet. -/
theorem returned_forward (table : Prefixes actions) (sheet : Fin degree.value) :
    table.returned.forward sheet = (Fin.Bijection.along id actions.values).forward sheet :=
  congrArg (fun matching : Fin.Bijection degree.value degree.value => matching.forward sheet)
    table.2.1.property.1

/-- Read all same retained return components without another orbit scan. -/
@[expose] def components (table : Prefixes actions) : table.returned.CompleteDecomposition := table.2.2

/-- Each actual cached incoming grid label is the original strict coarse prefix. -/
theorem incoming_forward (table : Prefixes actions) (row : Fin saved.entries.length) (sheet : Fin degree.value) :
    (table.incoming.values ⟨row.val, row.isLt.trans_eq actions.length.symm⟩).forward sheet =
      (Fin.Bijection.along id (actions.values.take row.val)).forward sheet :=
  table.incoming.forward _ sheet

end Prefixes

namespace Word

variable {saved : prepared.FrameSources frame walk} {width : Nat} {width_eq : width = 2 ^ chosenDepth}
  {row : Fin saved.entries.length}
  {regular : {face : Fin faces.regulars.length //
    (faces.regularAt face).cell = (saved.entries[row.val]'row.isLt).1}}

/-- Read the same retained native key block. -/
@[expose] def keys (word : saved.Word width width_eq row regular) : List PreparedBoxBoundary.Edge := word.1.val

/-- Read the same original located exterior word without another source or entry search. -/
@[expose] def located (word : saved.Word width width_eq row regular) :
    EdgeBank.Exterior.LocatedWord (exteriors.get regular.val) word.keys := word.2.val

/-- The retained block still reads the same original global key values. -/
theorem keys_eq (word : saved.Word width width_eq row regular) :
    word.keys = saved.nativeWord width width_eq row := word.1.property

/-- Every located position retains the complete same original source occurrence. -/
theorem source_eq (word : saved.Word width width_eq row regular) (child : Fin width)
    (bound : child.val < word.located.1.length) :
    Occurrence.ofIndex exteriors regular.val (word.located.1[child.val]'bound) =
      saved.occurrenceAt width width_eq row child := word.2.property.2 child bound

/-- The original located position spine keeps one occurrence per native child. -/
theorem length (word : saved.Word width width_eq row regular) : word.located.1.length = width :=
  word.2.property.1

/-- The same retained key values form the exact oriented side of their stored ordinary face. -/
theorem keys_side (word : saved.Word width width_eq row regular) :
    word.keys = (saved.entries[row.val]'row.isLt).2.edges chosenDepth
      (faces.regularAt regular.val).cell.box :=
  (word.keys_eq.trans (saved.nativeWord_eq width width_eq row)).trans
    (congrArg (fun cell => (saved.entries[row.val]'row.isLt).2.edges chosenDepth cell.box)
      regular.property).symm

/-- The stored native key block propagates the original coarse sheet through the same saved corner labels. -/
theorem matching_word (word : saved.Word width width_eq row regular) (sheet : Fin degree.value) :
    (Fin.Bijection.along
      (fun key => EdgeBank.lookup key.1 key.2 (refined.moves regular.val).entries) word.keys).forward
        ((Side.startCorner refined regular.val (saved.entries[row.val]'row.isLt).2).label sheet) =
      (Side.finishCorner refined regular.val (saved.entries[row.val]'row.isLt).2).label
        ((Side.matching refined regular.val (saved.entries[row.val]'row.isLt).2).forward sheet) :=
  (congrArg (fun keys => (Fin.Bijection.along
    (fun key => EdgeBank.lookup key.1 key.2 (refined.moves regular.val).entries) keys).forward
      ((Side.startCorner refined regular.val (saved.entries[row.val]'row.isLt).2).label sheet))
    word.keys_side).trans
      (Side.matching_word refined regular.val (saved.entries[row.val]'row.isLt).2 sheet)

/-- Lift the same stored native entries once at an actual incoming local sheet.

The original `liftEntries` carries its signed matching accumulator through
all retained entries. Both the located word and actual indexed edge list
remain the original `LiftedWord` data, with no repeated key lookup.
-/
def lift (word : saved.Word width width_eq row regular) (incoming : Fin degree.value) :
    EdgeBank.Exterior.LiftedWord (exteriors.get regular.val) word.keys incoming :=
  let located := word.located
  let lifted := EdgeBank.liftEntries located.entries incoming
  ⟨located, lifted, rfl⟩

/-- The supplied indexed block joins the same original corners at its actual coarse sheet action.

Only the key-list proposition is transported through the saved scalar
readback. The retained `LiftedWord` itself remains at its actual key cache;
its fine endpoints and signed matching are supplied by the original owner.
-/
theorem endpoints (word : saved.Word width width_eq row regular) (sheet : Fin degree.value)
    (lifted : EdgeBank.Exterior.LiftedWord (exteriors.get regular.val) word.keys
      ((Side.startCorner refined regular.val (saved.entries[row.val]'row.isLt).2).label sheet)) :
    PathEndpoints OrientedEdge.start
      OrientedEdge.finish lifted.edges
        ((Side.startCorner refined regular.val (saved.entries[row.val]'row.isLt).2).index sheet)
        ((Side.finishCorner refined regular.val (saved.entries[row.val]'row.isLt).2).index
          ((Side.matching refined regular.val (saved.entries[row.val]'row.isLt).2).forward sheet)) := by
  let side := (saved.entries[row.val]'row.isLt).2
  let first := Side.startCorner refined regular.val side
  let last := Side.finishCorner refined regular.val side
  have original := ((side.edges_endpoints chosenDepth (faces.regularAt regular.val).cell.box).castStart
    (Side.startCorner_point refined regular.val side).symm).castFinish
      (Side.finishCorner_point refined regular.val side).symm
  have path := Eq.mpr (congrArg (fun keys =>
    PathEndpoints Prod.fst Prod.snd keys first.point last.point) word.keys_side) original
  have actual := lifted.endpoints first.point last.point first.member last.member path
  have finish := congrArg ((refined.mesh regular.val).vertices.index last.point last.member)
    (word.matching_word sheet)
  exact actual.castFinish finish

/-- The same retained entry list has one actual payload per original native child. -/
theorem entries_length (word : saved.Word width width_eq row regular) : word.located.entries.length = width :=
  ((congrArg List.length word.located.2.property.1).trans
    (Map.length_map (exteriors.get regular.val).entryAt word.located.1)).trans word.length

/-- One stored native payload reads the same complete original source edge at its supplied local sheet.

Both the original bounded exterior position and its cached signed entry
are retained. Only their scalar readbacks are composed; no coordinate-only
replacement or new exterior lookup is used.
-/
theorem entry_source (word : saved.Word width width_eq row regular) (child : Fin width)
    (entryBound : child.val < word.located.entries.length) (localSheet : Fin degree.value) :
    identified.occurrenceEdge (saved.occurrenceAt width width_eq row child) localSheet =
      VertexSewing.OrientedEdge.map (identified.cellMap regular.val)
        ((word.located.entries[child.val]'entryBound).1.indexedEdge
          (word.located.entries[child.val]'entryBound).2 localSheet) := by
  have positionBound : child.val < word.located.1.length := child.isLt.trans_eq word.length.symm
  have mappedBound : child.val < (word.located.1.map (exteriors.get regular.val).entryAt).length :=
    entryBound.trans_eq (congrArg List.length word.located.2.property.1)
  have selected := (getElem_congr word.located.2.property.1 (Eq.refl child.val) entryBound).trans
    (Map.getElem_map (exteriors.get regular.val).entryAt word.located.1 child.val positionBound mappedBound)
  have original := congrArg (fun occurrence => identified.occurrenceEdge occurrence localSheet)
    (word.source_eq child positionBound)
  exact original.symm.trans (congrArg (fun entry : EdgeBank.Entry (refined.mesh regular.val).vertices × Bool =>
    VertexSewing.OrientedEdge.map (identified.cellMap regular.val)
      (entry.1.indexedEdge entry.2 localSheet)) selected.symm)

/-- The same stored corner matching and actual native strict-prefix table.

The corner classification is read once for this row. Its forward law
retains the original global-to-local label map; the native table uses
only this word's original cached signed entries.
-/
@[expose] def Prefixes (word : saved.Word width width_eq row regular) : Type :=
  (_start : {value : Fin.Bijection degree.value degree.value // ∀ sheet,
    value.forward sheet =
      (Side.startCorner refined regular.val (saved.entries[row.val]'row.isLt).2).label sheet}) ×
    Fin.Bijection.Prefixes (fun selected : EdgeBank.Entry (refined.mesh regular.val).vertices × Bool =>
      EdgeBank.signedMatching selected.1 selected.2)
      (Fin.Bijection.identity degree.value) word.located.entries

/-- Retain this same word's original corner classification and actual entry-prefix actions once. -/
def preparePrefixes (word : saved.Word width width_eq row regular) : word.Prefixes :=
  let corner := Side.startCorner refined regular.val (saved.entries[row.val]'row.isLt).2
  let comparison := (cells.get corner.face).comparison.corners corner.right corner.top
  let start := comparison.matching
  let incoming := Fin.Bijection.prefixes (fun selected : EdgeBank.Entry (refined.mesh regular.val).vertices × Bool =>
      EdgeBank.signedMatching selected.1 selected.2)
    (Fin.Bijection.identity degree.value) word.located.entries
  ⟨⟨start, comparison.matching_forward⟩, incoming⟩

namespace Prefixes

variable {word : saved.Word width width_eq row regular}

/-- Read the same cached original corner matching. -/
@[expose] def start (table : word.Prefixes) : Fin.Bijection degree.value degree.value := table.1.val

/-- Read the same stored native entry-prefix table. -/
@[expose] def incoming (table : word.Prefixes) :
    Fin.Bijection.Prefixes (fun selected : EdgeBank.Entry (refined.mesh regular.val).vertices × Bool =>
      EdgeBank.signedMatching selected.1 selected.2)
      (Fin.Bijection.identity degree.value) word.located.entries := table.2

/-- The stored corner action gives the same original local source label. -/
theorem start_forward (table : word.Prefixes) (sheet : Fin degree.value) :
    table.start.forward sheet =
      (Side.startCorner refined regular.val (saved.entries[row.val]'row.isLt).2).label sheet := table.1.property sheet

end Prefixes

end Word

/-- Prepare native prefixes on the same already stored word cache, once per retained coarse row. -/
def prepareNative {saved : prepared.FrameSources frame walk} {width : Nat} {width_eq : width = 2 ^ chosenDepth}
    {regulars : Data.Vector.DependentVector (fun row : Fin saved.entries.length =>
      {face : Fin faces.regulars.length //
        (faces.regularAt face).cell = (saved.entries[row.val]'row.isLt).1})}
    (words : Data.Vector.DependentVector (fun row : Fin saved.entries.length =>
      saved.Word width width_eq row (regulars.get row))) :
    Data.Vector.DependentVector (fun row => (words.get row).Prefixes) :=
  Data.Vector.DependentVector.mapValues words (target := fun _ word => word.Prefixes)
    (fun _ word => word.preparePrefixes)

/-- The same original source list has the exact coarse-row by native-child size. -/
theorem source_length (saved : prepared.FrameSources frame walk) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) : saved.positions.length = width * saved.entries.length :=
  (saved.positions_length.trans (congrArg List.length saved.keys_eq)).trans
    ((Flatten.flatMap_length_of_constant saved.entries (fun entry => entry.2.edges chosenDepth entry.1.box) width
      (fun entry _member => (entry.2.edges_length chosenDepth entry.1.box).trans width_eq.symm)).trans
        (Nat.mul_comm saved.entries.length width))

/-- The saved native frame has an actual original first key occurrence. -/
theorem keys_positive (saved : prepared.FrameSources frame walk) : 0 < saved.keys.length :=
  Nat.lt_of_lt_of_eq (Nat.mul_pos (Nat.two_pow_pos chosenDepth) saved.entries_positive)
    ((saved.source_length (2 ^ chosenDepth) rfl).symm.trans saved.positions_length)

/-- Decode an actual saved native source into its same coarse row and original child coordinate. -/
@[expose] def coordinate (saved : prepared.FrameSources frame walk) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (source : Fin saved.positions.length) :
    Fin saved.entries.length × Fin width :=
  let positive : 0 < width := width_eq.symm ▸ Nat.two_pow_pos chosenDepth
  let coded := Fin.cast (saved.source_length width width_eq) source
  ⟨Fin.Product.Code.first positive coded, Fin.Product.Code.second positive coded⟩

/-- Decoding the same saved source product coordinate recovers its original row and child. -/
theorem coordinate_sourceIndex (saved : prepared.FrameSources frame walk) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (row : Fin saved.entries.length) (child : Fin width) :
    saved.coordinate width width_eq (saved.sourceIndex width width_eq row child) = (row, child) := by
  have positive : 0 < width := width_eq.symm ▸ Nat.two_pow_pos chosenDepth
  have code : Fin.cast (saved.source_length width width_eq) (saved.sourceIndex width width_eq row child) =
      Fin.Product.Code.encode row child :=
    Fin.ext (congrArg (fun value => value + child.val) (Nat.mul_comm row.val width))
  exact Prod.ext ((congrArg (Fin.Product.Code.first positive) code).trans
    (Fin.Product.Code.first_encode positive row child))
      ((congrArg (Fin.Product.Code.second positive) code).trans
        (Fin.Product.Code.second_encode positive row child))

/-- Re-encoding an original source's coordinate retains that same saved position. -/
theorem sourceIndex_coordinate (saved : prepared.FrameSources frame walk) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (source : Fin saved.positions.length) :
    saved.sourceIndex width width_eq (saved.coordinate width width_eq source).1
      (saved.coordinate width width_eq source).2 = source := by
  have positive : 0 < width := width_eq.symm ▸ Nat.two_pow_pos chosenDepth
  let coded := Fin.cast (saved.source_length width width_eq) source
  have decoded := congrArg Fin.val (Fin.Product.Code.encode_decode positive coded)
  apply Fin.ext
  change (saved.coordinate width width_eq source).1.val * width +
    (saved.coordinate width width_eq source).2.val = source.val
  exact (congrArg (fun value => value + (saved.coordinate width width_eq source).2.val)
    (Nat.mul_comm _ _)).trans decoded

/-- A saved coarse row within the original horizontal block has the bottom orientation. -/
theorem row_bottom_of_lt (saved : prepared.FrameSources frame walk) (row : Fin saved.entries.length)
    (below : row.val < bank.grid.xIntervals.length) :
    (saved.entries[row.val]'row.isLt).2 = .bottom := by
  let horizontal := bank.grid.xIntervals
  let makeBottom := fun interval =>
    ((⟨interval, saved.endpoints.2.2.1.interval⟩ : ClearGrid.Cell curve.polynomial bank.ambient), GridSide.bottom)
  let rest := bank.grid.yIntervals.map (fun interval =>
      ((⟨saved.endpoints.2.1.interval, interval⟩ : ClearGrid.Cell curve.polynomial bank.ambient), GridSide.right)) ++
    (horizontal.reverse.map (fun interval =>
      ((⟨interval, saved.endpoints.2.2.2.interval⟩ : ClearGrid.Cell curve.polynomial bank.ambient), GridSide.top)) ++
      bank.grid.yIntervals.reverse.map (fun interval =>
        ((⟨saved.endpoints.1.interval, interval⟩ : ClearGrid.Cell curve.polynomial bank.ambient), GridSide.left)))
  have entriesRead : saved.entries = horizontal.map makeBottom ++ rest := saved.entries_eq
  have bottomBound : row.val < (horizontal.map makeBottom).length :=
    below.trans_eq (Map.length_map makeBottom horizontal).symm
  have read := (getElem_congr entriesRead rfl row.isLt).trans
    (Append.getElem_append_left (horizontal.map makeBottom) rest row.val bottomBound _)
  have mapped := Map.getElem_map makeBottom horizontal row.val below bottomBound
  exact congrArg Prod.snd (read.trans mapped)

/-- A saved source in the complete native bottom prefix decodes to an original bottom row. -/
theorem coordinate_bottom_of_lt (saved : prepared.FrameSources frame walk) (width : Nat)
    (width_eq : width = 2 ^ chosenDepth) (source : Fin saved.positions.length)
    (below : source.val < width * bank.grid.xIntervals.length) :
    (saved.entries[(saved.coordinate width width_eq source).1.val]'
      (saved.coordinate width width_eq source).1.isLt).2 = .bottom := by
  have rowBound : (saved.coordinate width width_eq source).1.val < bank.grid.xIntervals.length :=
    Purelib.Data.Nat.Division.div_lt_of_lt_mul below
  exact saved.row_bottom_of_lt (saved.coordinate width width_eq source).1 rowBound

/-- The actual original source-occurrence vector in saved native order.

The same retained origins are read once. Every entry remains a complete
original Occurrence, with its face, bounded exterior position and signed
payload; no root, mesh or exterior producer is an input index or callback.
-/
@[expose] def SourceOccurrences (saved : prepared.FrameSources frame walk) : Type 1 :=
  {values : Data.Vector exteriors.Occurrence saved.positions.length // ∀ source,
    values source = (prepared.origins.get (saved.positions[source.val]'source.isLt)).occurrence}

/-- Retain each same saved original occurrence once before producing the all-sheet words. -/
def prepareOccurrences (saved : prepared.FrameSources frame walk) : saved.SourceOccurrences :=
  let count := saved.positions.length
  let values := Data.Vector.Basic.vectorOfFn (n := count) fun source =>
    (prepared.origins.get (saved.positions[source.val]'source.isLt)).occurrence
  ⟨values, Data.Vector.Basic.vectorOfFn_apply _⟩

namespace SourceOccurrences

variable {saved : prepared.FrameSources frame walk}

/-- Read the same actual original occurrence cache at its retained native position. -/
@[expose] def get (occurrences : saved.SourceOccurrences) (source : Fin saved.positions.length) :
    exteriors.Occurrence := occurrences.val source

/-- Every stored occurrence is the same complete original saved origin payload. -/
theorem get_eq (occurrences : saved.SourceOccurrences) (source : Fin saved.positions.length) :
    occurrences.get source = (prepared.origins.get (saved.positions[source.val]'source.isLt)).occurrence :=
  occurrences.property source

/-- A saved source occurrence reads its identical bounded key in the same original native order. -/
theorem key_eq (occurrences : saved.SourceOccurrences) (source : Fin saved.positions.length) :
    (occurrences.get source).key =
      saved.keys[source.val]'(source.isLt.trans_eq saved.positions_length) := by
  let read := fun position => (prepared.origins.get position).occurrence.key
  have mappedBound : source.val < (saved.positions.map read).length :=
    source.isLt.trans_eq (Map.length_map read saved.positions).symm
  have mapped := Map.getElem_map read saved.positions source.val source.isLt mappedBound
  have retained := getElem_congr saved.positions_keys (Eq.refl source.val) mappedBound
  exact (congrArg Occurrence.key (occurrences.get_eq source)).trans (mapped.symm.trans retained)

/-- The target of each actual native source is the source of its original cyclic successor.

The exact saved key word is the supplied closed perimeter's original
refinement. Its bounded cyclic endpoint law preserves every signed
occurrence and includes the final-to-first join without a coordinate search.
-/
theorem cyclic_key (occurrences : saved.SourceOccurrences) (index : Fin saved.keys.length) :
    (occurrences.get (Fin.cast saved.positions_length.symm index)).key.2 =
      (occurrences.get (Fin.cast saved.positions_length.symm
        (Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index))).key.1 := by
  let anchor := point bank.ambient.xLower bank.ambient.yLower
  have path : PathEndpoints Prod.fst Prod.snd saved.keys anchor anchor :=
    Eq.mpr (congrArg (fun keys => PathEndpoints Prod.fst Prod.snd keys anchor anchor) saved.keys_walk)
      (walk.refinedKeys_endpoints chosenDepth)
  have joined := path.cyclic_get saved.keys_positive index
  exact (congrArg Prod.snd (occurrences.key_eq (Fin.cast saved.positions_length.symm index))).trans
    (joined.trans (congrArg Prod.fst (occurrences.key_eq (Fin.cast saved.positions_length.symm
      (Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index)))).symm)

/-- The original key of each saved source occurrence belongs to the same retained signed key word.

The original position readback supplies the bounded occurrence, and the
saved key-word identity transports its actual membership. Repeated keys
remain attached to their original source positions.
-/
theorem key_mem (occurrences : saved.SourceOccurrences) (source : Fin saved.positions.length) :
    (occurrences.get source).key ∈ saved.keys := by
  have member : (occurrences.get source).key ∈
      saved.positions.map (fun position => (prepared.origins.get position).occurrence.key) :=
    Map.mem_map.mpr ⟨saved.positions[source.val]'source.isLt, List.getElem_mem source.isLt,
      (congrArg Occurrence.key (occurrences.get_eq source)).symm⟩
  exact Eq.mp (congrArg (fun keys => (occurrences.get source).key ∈ keys) saved.positions_keys) member

/-- The actual affine point of a saved source occurrence stays on the same ambient boundary.

The retained occurrence's original signed-point readback identifies its
ordered key line. Membership in the saved native key word then applies
the original side-specific boundary law at the supplied unit parameter.
-/
theorem point_boundary (occurrences : saved.SourceOccurrences) (source : Fin saved.positions.length)
    {time : Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    Box.Boundary.OnBoxBoundary bank.ambient ((occurrences.get source).point time) :=
  Eq.mpr (congrArg (fun value => Box.Boundary.OnBoxBoundary bank.ambient value)
    ((occurrences.get source).point_eq time))
      (saved.key_line_boundary _ (occurrences.key_mem source) unit)

/-- Every actual unit point on a saved signed source pays the same retained grid-radius square.

The bound is inherited from actual ambient-boundary membership of this
point, including corners and either signed traversal orientation. No
endpoint-only norm inference or additional containment premise is used.
-/
theorem point_norm_lower (occurrences : saved.SourceOccurrences) (source : Fin saved.positions.length)
    {time : Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    bank.radius ^ 2 ≤ Gaussian.Norm.Basic.normSq ((occurrences.get source).point time) :=
  bank.boundary_norm_lower (occurrences.point_boundary source unit)

/-- The same cached final bottom-side source reads the exact original ambient bottom-right endpoint.

The retained coarse row and final child select the original bounded source.
Its stored signed key and pointwise affine law supply the endpoint reading;
no occurrence, parameter root or target-header cache is prepared again.
-/
theorem bottomRight_point (occurrences : saved.SourceOccurrences) (row : saved.BottomRightRow)
    (width : Nat) (width_eq : width = 2 ^ chosenDepth) :
    (occurrences.get (row.source width width_eq)).point 1 =
      (⟨bank.ambient.xUpper, bank.ambient.yLower⟩ : Canonical) :=
  ((occurrences.get (row.source width width_eq)).point_eq 1).trans
    ((Geometry.Rational.Affine.line_one _ _).trans
      ((congrArg Prod.snd (occurrences.key_eq (row.source width width_eq))).trans
        (row.key_finish width width_eq)))

/-- Actual normalized signed readings on a saved frame source share one automatic spatial quadrance floor.

The original source-occurrence cache supplies boundary membership at both
rational parameters. Its retained grid radius and ambient box therefore
pay both reciprocal factors internally, while the same signed inverse
bank supplies the numerator bound and both independent residual clocks.
-/
theorem normalized_movement_bound (occurrences : saved.SourceOccurrences)
    (source : Fin saved.positions.length)
    (coordinates : Occurrence.Coordinates (occurrences.get source)) (sheet : Fin degree.value)
    {time otherTime : Rational} {inside : 0 ≤ time ∧ time ≤ 1}
    {otherInside : 0 ≤ otherTime ∧ otherTime ≤ 1}
    (first : Occurrence.Samples (occurrences.get source) coordinates sheet time inside)
    (second : Occurrence.Samples (occurrences.get source) coordinates sheet otherTime otherInside)
    (numeratorPower denominatorPower firstIndex secondIndex : Nat) :
    normSq (first.geometric.sample firstIndex ^ numeratorPower *
        ((occurrences.get source).point time ^ denominatorPower)⁻¹ -
      second.geometric.sample secondIndex ^ numeratorPower *
        ((occurrences.get source).point otherTime ^ denominatorPower)⁻¹) ≤
      2 * ((Occurrence.Coordinates.sourceBox (occurrences.get source) coordinates sheet).normSqBound ^
          numeratorPower *
          (inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) denominatorPower *
            normSq ((occurrences.get source).point time - (occurrences.get source).point otherTime)) +
        (ApproximationQuotientVariation.powerSlope
            (Occurrence.Coordinates.sourceBox (occurrences.get source) coordinates sheet).normSqBound numeratorPower *
          (16 * ((occurrences.get source).movementScale * (time - otherTime) ^ 2 +
            quarterRadius 1 firstIndex +
            quarterRadius 1 secondIndex) /
              (occurrences.get source).derivativeMargin)) *
          ((bank.radius ^ 2) ^ denominatorPower)⁻¹) :=
  Occurrence.Samples.normalized_power_movement_bound first second numeratorPower denominatorPower firstIndex secondIndex
    bank.ambient.normSqBound_nonneg (Rat.Fraction.Order.Arithmetic.pow_pos_direct bank.radius_positive 2)
    (bank.ambient.normSq_le_normSqBound (occurrences.point_boundary source inside).1)
    (bank.ambient.normSq_le_normSqBound (occurrences.point_boundary source otherInside).1)
    (occurrences.point_norm_lower source inside) (occurrences.point_norm_lower source otherInside)

end SourceOccurrences

section WordFamilies

variable {saved : prepared.FrameSources frame walk} {width : Nat} {width_eq : width = 2 ^ chosenDepth}
  {regulars : Data.Vector.DependentVector (fun row : Fin saved.entries.length =>
    {face : Fin faces.regulars.length //
      (faces.regularAt face).cell = (saved.entries[row.val]'row.isLt).1})}
  {words : Data.Vector.DependentVector (fun row : Fin saved.entries.length =>
    saved.Word width width_eq row (regulars.get row))}
  {actions : saved.Actions regulars}

/-- Read the original start corner of one same retained coarse frame-side occurrence. -/
@[expose] def firstCorner (saved : prepared.FrameSources frame walk)
    (regulars : Data.Vector.DependentVector (fun row : Fin saved.entries.length =>
      {face : Fin faces.regulars.length //
        (faces.regularAt face).cell = (saved.entries[row.val]'row.isLt).1}))
    (row : Fin saved.entries.length) : refined.Corner :=
  Side.startCorner refined (regulars.get row).val (saved.entries[row.val]'row.isLt).2

/-- Read the original finish corner of the same retained coarse frame-side occurrence. -/
@[expose] def lastCorner (saved : prepared.FrameSources frame walk)
    (regulars : Data.Vector.DependentVector (fun row : Fin saved.entries.length =>
      {face : Fin faces.regulars.length //
        (faces.regularAt face).cell = (saved.entries[row.val]'row.isLt).1}))
    (row : Fin saved.entries.length) : refined.Corner :=
  Side.finishCorner refined (regulars.get row).val (saved.entries[row.val]'row.isLt).2

/-- The retained start corner has the exact start coordinate of its original coarse side. -/
theorem firstCorner_point (row : Fin saved.entries.length) :
    (saved.firstCorner regulars row).point =
      (saved.entries[row.val]'row.isLt).2.start (saved.entries[row.val]'row.isLt).1.box :=
  (Side.startCorner_point refined (regulars.get row).val (saved.entries[row.val]'row.isLt).2).trans
    (congrArg (fun cell => (saved.entries[row.val]'row.isLt).2.start cell.box) (regulars.get row).property)

/-- The retained finish corner has the exact finish coordinate of its original coarse side. -/
theorem lastCorner_point (row : Fin saved.entries.length) :
    (saved.lastCorner regulars row).point =
      (saved.entries[row.val]'row.isLt).2.finish (saved.entries[row.val]'row.isLt).1.box :=
  (Side.finishCorner_point refined (regulars.get row).val (saved.entries[row.val]'row.isLt).2).trans
    (congrArg (fun cell => (saved.entries[row.val]'row.isLt).2.finish cell.box) (regulars.get row).property)

/-- The same stored coarse corners form the original complete closed perimeter path.

The zeroth dyadic side is its single actual oriented endpoint pair.
Pointwise stored face readbacks identify each pair before the original
coarse endpoint path is transported; no equality of indexing functions is used.
-/
theorem corner_path :
    PathEndpoints (fun row => (saved.firstCorner regulars row).point)
      (fun row => (saved.lastCorner regulars row).point)
      (List.ofFn fun row : Fin saved.entries.length => row)
      (point bank.ambient.xLower bank.ambient.yLower)
      (point bank.ambient.xLower bank.ambient.yLower) := by
  let coordinate := fun entry : ClearGrid.Cell curve.polynomial bank.ambient × GridSide =>
    (entry.2.start entry.1.box, entry.2.finish entry.1.box)
  have coarse : ∀ entries : List (ClearGrid.Cell curve.polynomial bank.ambient × GridSide),
      entries.flatMap (fun entry => entry.2.edges 0 entry.1.box) = entries.map coordinate := by
    intro entries
    induction entries with
    | nil => rfl
    | cons entry tail previous =>
        have single : entry.2.edges 0 entry.1.box = [coordinate entry] := by
          rcases entry with ⟨cell, side⟩
          cases side <;> rfl
        exact congrArg₂ List.append single previous
  let read := fun row : Fin saved.entries.length =>
    ((saved.firstCorner regulars row).point, (saved.lastCorner regulars row).point)
  have original : List.ofFn read = saved.entries.flatMap (fun entry => entry.2.edges 0 entry.1.box) :=
    (OfFn.Basic.ofFn_congr (fun row => Prod.ext (firstCorner_point row) (lastCorner_point row))).trans
      (((OfFn.Basic.map_ofFn (function := fun row : Fin saved.entries.length => saved.entries[row.val]'row.isLt)
        (transform := coordinate)).symm.trans
          (congrArg (List.map coordinate) (OfFn.Basic.ofFn_getElem saved.entries))).trans
            (coarse saved.entries).symm)
  let base := point bank.ambient.xLower bank.ambient.yLower
  have actual : PathEndpoints Prod.fst Prod.snd (List.ofFn read) base base :=
    Eq.mpr (congrArg (fun word => PathEndpoints Prod.fst Prod.snd word base base) original) saved.coarse_endpoints
  have mapped : (List.ofFn fun row : Fin saved.entries.length => row).map read = List.ofFn read :=
    OfFn.Basic.map_ofFn
  exact (PathEndpoints.map_edges_iff read).mp
    (Eq.mpr (congrArg (fun word => PathEndpoints Prod.fst Prod.snd word base base) mapped) actual)

/-- Read the first original coarse corner from the same supplied retained face table. -/
@[expose] def anchorCorner (saved : prepared.FrameSources frame walk)
    (regulars : Data.Vector.DependentVector (fun row : Fin saved.entries.length =>
      {face : Fin faces.regulars.length //
        (faces.regularAt face).cell = (saved.entries[row.val]'row.isLt).1})) : refined.Corner :=
  saved.firstCorner regulars ⟨0, saved.entries_positive⟩

/-- Read the same native, corner and coarse prefix values at one original source coordinate.

The two compositions act on original global grid labels, then the stored
corner classification, then the actual native strict prefix. Every
factor is an existing cached bijection, supplied as a value.
-/
@[expose] def atCoordinate (words : Data.Vector.DependentVector (fun row : Fin saved.entries.length =>
      saved.Word width width_eq row (regulars.get row)))
    (coarse : Prefixes actions) (native : Data.Vector.DependentVector (fun row => (words.get row).Prefixes))
    (coordinate : Fin saved.entries.length × Fin width) : Fin.Bijection degree.value degree.value :=
  let word := words.get coordinate.1
  let row := native.get coordinate.1
  let localIndex : Fin word.located.entries.length :=
    ⟨coordinate.2.val, coordinate.2.isLt.trans_eq word.entries_length.symm⟩
  let coarseIndex : Fin actions.values.length :=
    ⟨coordinate.1.val, coordinate.1.isLt.trans_eq actions.length.symm⟩
  ((Word.Prefixes.incoming row).values localIndex).comp
    ((Word.Prefixes.start row).comp ((Prefixes.incoming coarse).values coarseIndex))

/-- The actual incoming bijection cache at every saved native source occurrence. -/
@[expose] def Incoming (words : Data.Vector.DependentVector (fun row : Fin saved.entries.length =>
      saved.Word width width_eq row (regulars.get row)))
    (coarse : Prefixes actions) (native : Data.Vector.DependentVector (fun row => (words.get row).Prefixes)) : Type :=
  {values : Data.Vector (Fin.Bijection degree.value degree.value) saved.positions.length // ∀ source,
    values source = atCoordinate words coarse native (saved.coordinate width width_eq source)}

/-- Retain all actual incoming bijections once before the initial-sheet word callbacks. -/
def prepareIncoming (words : Data.Vector.DependentVector (fun row : Fin saved.entries.length =>
      saved.Word width width_eq row (regulars.get row)))
    (coarse : Prefixes actions) (native : Data.Vector.DependentVector (fun row => (words.get row).Prefixes)) :
    Incoming words coarse native :=
  let count := saved.positions.length
  let values := Data.Vector.Basic.vectorOfFn (n := count) fun source =>
    atCoordinate words coarse native (saved.coordinate width width_eq source)
  ⟨values, Data.Vector.Basic.vectorOfFn_apply _⟩

namespace Incoming

variable {coarse : Prefixes actions} {native : Data.Vector.DependentVector (fun row => (words.get row).Prefixes)}

/-- Read the same actual incoming-bijection vector. -/
@[expose] def values (incoming : Incoming words coarse native) :
    Data.Vector (Fin.Bijection degree.value degree.value) saved.positions.length := incoming.val

/-- Every stored incoming action is the original cached coarse, corner and native composition. -/
theorem get_eq (incoming : Incoming words coarse native) (source : Fin saved.positions.length) :
    incoming.values source = atCoordinate words coarse native (saved.coordinate width width_eq source) :=
  incoming.property source

/-- The exact original row and child source reads the same retained incoming composition. -/
theorem get_sourceIndex (incoming : Incoming words coarse native) (row : Fin saved.entries.length)
    (child : Fin width) : incoming.values (saved.sourceIndex width width_eq row child) =
      atCoordinate words coarse native (row, child) :=
  (incoming.get_eq _).trans (congrArg (atCoordinate words coarse native)
    (saved.coordinate_sourceIndex width width_eq row child))

/-- The actual saved source uses its original strict native prefix after the same coarse and corner labels.

The coarse and native tables are read as values. Their scalar forward
laws compose through the original stored corner classification, retaining
negative signed-entry actions and the exact original native child index.
-/
theorem source_forward (incoming : Incoming words coarse native) (row : Fin saved.entries.length)
    (child : Fin width) (sheet : Fin degree.value) :
    (incoming.values (saved.sourceIndex width width_eq row child)).forward sheet =
      (Fin.Bijection.along
        (fun selected : EdgeBank.Entry (refined.mesh (regulars.get row).val).vertices × Bool =>
          EdgeBank.signedMatching selected.1 selected.2)
        ((words.get row).located.entries.take child.val)).forward
          ((Side.startCorner refined (regulars.get row).val (saved.entries[row.val]'row.isLt).2).label
            ((Fin.Bijection.along id (actions.values.take row.val)).forward sheet)) := by
  let word := words.get row
  let nativeRow := native.get row
  let localIndex : Fin word.located.entries.length :=
    ⟨child.val, child.isLt.trans_eq word.entries_length.symm⟩
  let coarseIndex : Fin actions.values.length := ⟨row.val, row.isLt.trans_eq actions.length.symm⟩
  let nativeStep := fun selected : EdgeBank.Entry (refined.mesh (regulars.get row).val).vertices × Bool =>
    EdgeBank.signedMatching selected.1 selected.2
  have stored := congrArg (fun matching : Fin.Bijection degree.value degree.value => matching.forward sheet)
    (incoming.get_sourceIndex row child)
  have nativeLabel := (Word.Prefixes.incoming nativeRow).forward localIndex
    ((Word.Prefixes.start nativeRow).forward (((Prefixes.incoming coarse).values coarseIndex).forward sheet))
  have start := (congrArg (Word.Prefixes.start nativeRow).forward (Prefixes.incoming_forward coarse row sheet)).trans
    (Word.Prefixes.start_forward nativeRow
      ((Fin.Bijection.along id (actions.values.take row.val)).forward sheet))
  exact stored.trans (nativeLabel.trans
    (congrArg (Fin.Bijection.along nativeStep (word.located.entries.take child.val)).forward start))

end Incoming

namespace Word

variable {row : Fin saved.entries.length}
  {regular : {face : Fin faces.regulars.length //
    (faces.regularAt face).cell = (saved.entries[row.val]'row.isLt).1}}

/-- The actual original source occurrences along one native block join its same mapped coarse corners.

The original lifted-word view is used only inside this proof. Its stored
signed entries determine each source label, and scalar source readbacks
identify the same common-bank edges. No executable cache is reconstructed
by the endpoint theorem.
-/
theorem source_endpoints (word : saved.Word width width_eq row regular)
    (occurrences : saved.SourceOccurrences) (gridSheet : Fin degree.value) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish
      (List.ofFn fun child : Fin width =>
        identified.occurrenceEdge (occurrences.get (saved.sourceIndex width width_eq row child))
          ((Fin.Bijection.along
            (fun selected : EdgeBank.Entry (refined.mesh regular.val).vertices × Bool =>
              EdgeBank.signedMatching selected.1 selected.2)
            (word.located.entries.take child.val)).forward
              ((Side.startCorner refined regular.val (saved.entries[row.val]'row.isLt).2).label gridSheet)))
      (identified.cellMap regular.val
        ((Side.startCorner refined regular.val (saved.entries[row.val]'row.isLt).2).index gridSheet))
      (identified.cellMap regular.val
        ((Side.finishCorner refined regular.val (saved.entries[row.val]'row.isLt).2).index
          ((Side.matching refined regular.val (saved.entries[row.val]'row.isLt).2).forward gridSheet))) := by
  let first := Side.startCorner refined regular.val (saved.entries[row.val]'row.isLt).2
  let last := Side.finishCorner refined regular.val (saved.entries[row.val]'row.isLt).2
  let start := first.label gridSheet
  let step := fun selected : EdgeBank.Entry (refined.mesh regular.val).vertices × Bool =>
    EdgeBank.signedMatching selected.1 selected.2
  let lifted : EdgeBank.Exterior.LiftedWord (exteriors.get regular.val) word.keys start :=
    ⟨word.located, EdgeBank.liftEntries word.located.entries start, rfl⟩
  let read := identified.cellMap regular.val
  let edgeMap := VertexSewing.OrientedEdge.map read
  have localPath := word.endpoints gridSheet lifted
  have paired := localPath.mapVertices read
  have interpreted : PathEndpoints (fun edge => read edge.start) (fun edge => read edge.finish)
      lifted.edges (read (first.index gridSheet))
        (read (last.index ((Side.matching refined regular.val (saved.entries[row.val]'row.isLt).2).forward
          gridSheet))) :=
    (PathEndpoints.map_edges_iff
      (fun edge : OrientedEdge (refined.mesh regular.val).vertices.count =>
        (read edge.start, read edge.finish))).mp paired
  have mapped : PathEndpoints OrientedEdge.start OrientedEdge.finish (lifted.edges.map edgeMap)
      (read (first.index gridSheet))
      (read (last.index ((Side.matching refined regular.val (saved.entries[row.val]'row.isLt).2).forward
        gridSheet))) := (PathEndpoints.map_edges_iff edgeMap).mpr interpreted
  have extent : lifted.edges.length = width :=
    (EdgeBank.Exterior.LiftedWord.entries_length lifted).trans word.entries_length
  have table :
      (List.ofFn fun child : Fin width =>
        identified.occurrenceEdge (occurrences.get (saved.sourceIndex width width_eq row child))
          ((Fin.Bijection.along step (word.located.entries.take child.val)).forward start)) =
      List.ofFn (fun index : Fin lifted.edges.length => edgeMap (lifted.edges[index.val]'index.isLt)) := by
    apply OfFn.Basic.ofFn_congr_size extent.symm
    intro child index equal
    have entryBound : child.val < word.located.entries.length := child.isLt.trans_eq word.entries_length.symm
    have liftedBound : child.val < lifted.edges.length := child.isLt.trans_eq extent.symm
    have originalBound : child.val < (EdgeBank.liftEntries word.located.entries start).length :=
      liftedBound.trans_eq (congrArg List.length lifted.2.property)
    have liftedRead := (getElem_congr lifted.2.property (Eq.refl child.val) liftedBound).trans
      (EdgeBank.liftEntries_getElem word.located.entries start child.val entryBound originalBound)
    have source := occurrences.get_eq (saved.sourceIndex width width_eq row child)
    change occurrences.get (saved.sourceIndex width width_eq row child) =
      saved.occurrenceAt width width_eq row child at source
    have actual := (congrArg (fun occurrence => identified.occurrenceEdge occurrence
      ((Fin.Bijection.along step (word.located.entries.take child.val)).forward start)) source).trans
        (word.entry_source child entryBound
          ((Fin.Bijection.along step (word.located.entries.take child.val)).forward start))
    exact actual.trans ((congrArg edgeMap liftedRead).symm.trans
      (congrArg edgeMap (getElem_congr (Eq.refl lifted.edges) equal liftedBound)))
  have same :
      (List.ofFn fun child : Fin width =>
        identified.occurrenceEdge (occurrences.get (saved.sourceIndex width width_eq row child))
          ((Fin.Bijection.along step (word.located.entries.take child.val)).forward start)) =
      lifted.edges.map edgeMap :=
    table.trans ((OfFn.Basic.map_ofFn (function := fun index : Fin lifted.edges.length =>
      lifted.edges[index.val]'index.isLt) (transform := edgeMap)).symm.trans
        (congrArg (List.map edgeMap) (OfFn.Basic.ofFn_getElem lifted.edges)))
  exact Eq.mpr (congrArg (fun edges => PathEndpoints OrientedEdge.start OrientedEdge.finish edges
    (read (first.index gridSheet))
    (read (last.index ((Side.matching refined regular.val (saved.entries[row.val]'row.isLt).2).forward
      gridSheet)))) same) mapped

end Word

/-- Actual all-sheet edge words on the same original occurrence and incoming-action caches.

The list for each original initial grid sheet is materialized once. Its
exact readback names the same original occurrence at its propagated local
source label; it is not a new geometric path or root owner.
-/
@[expose] def SheetWords (occurrences : saved.SourceOccurrences)
    (incoming : Data.Vector (Fin.Bijection degree.value degree.value) saved.positions.length) : Type :=
  {values : Data.Vector (List (OrientedEdge vertices.count)) degree.value // ∀ sheet,
    values sheet = Fin.Bijection.word
      (fun source localSheet => identified.occurrenceEdge (occurrences.get source) localSheet) incoming sheet}

/-- Build each original initial-sheet word once, reading only the same retained occurrences and incoming actions. -/
def prepareSheetWords (occurrences : saved.SourceOccurrences)
    (incoming : Data.Vector (Fin.Bijection degree.value degree.value) saved.positions.length) :
    SheetWords occurrences incoming :=
  let count := saved.positions.length
  let sheetCount := degree.value
  let read := fun (source : Fin count) localSheet =>
    identified.occurrenceEdge (occurrences.get source) localSheet
  let values := Data.Vector.Basic.vectorOfFn (n := sheetCount) fun sheet =>
    Fin.Bijection.word (sourceCount := count) read incoming sheet
  ⟨values, Data.Vector.Basic.vectorOfFn_apply _⟩

namespace SheetWords

variable {occurrences : saved.SourceOccurrences}
  {incoming : Data.Vector (Fin.Bijection degree.value degree.value) saved.positions.length}

/-- Read the same materialized initial-sheet word without constructing any indexed edge again. -/
@[expose] def get (stored : SheetWords occurrences incoming) (sheet : Fin degree.value) :
    List (OrientedEdge vertices.count) := stored.val sheet

/-- The same saved word retains its original ordered occurrence and actual incoming sheet readbacks. -/
theorem get_eq (stored : SheetWords occurrences incoming) (sheet : Fin degree.value) :
    stored.get sheet = Fin.Bijection.word
      (fun source localSheet => identified.occurrenceEdge (occurrences.get source) localSheet) incoming sheet :=
  stored.property sheet

/-- Each saved initial-sheet word has one edge per same original native source occurrence. -/
theorem length (stored : SheetWords occurrences incoming) (sheet : Fin degree.value) :
    (stored.get sheet).length = saved.positions.length :=
  (congrArg List.length (stored.get_eq sheet)).trans OfFn.Basic.length_ofFn

/-- Reading a saved word edge keeps the exact original occurrence and its actual incoming local label. -/
theorem get_source (stored : SheetWords occurrences incoming) (sheet : Fin degree.value)
    (source : Fin saved.positions.length) (bound : source.val < (stored.get sheet).length) :
    (stored.get sheet)[source.val]'bound =
      identified.occurrenceEdge (occurrences.get source) ((incoming source).forward sheet) :=
  (getElem_congr (stored.get_eq sheet) (Eq.refl source.val) bound).trans
    (OfFn.Basic.getElem_ofFn
      (fun source => identified.occurrenceEdge (occurrences.get source) ((incoming source).forward sheet)) source
        (source.isLt.trans_eq (OfFn.Basic.length_ofFn).symm))

/-- Every original frame lift occurs in its actual return-component word with full multiplicity.

The source-major all-sheet table first permutes each complete local sheet
family through its retained incoming bijection. Ordered finite block
swaps then group the same saved words by every component of the actual
original return decomposition, including singleton components.
-/
theorem reordering {coarse : Prefixes actions}
    {native : Data.Vector.DependentVector (fun row => (words.get row).Prefixes)}
    (actual : Incoming words coarse native) (stored : SheetWords occurrences actual.values) :
    EdgeReordering prepared.frameEdges
      ((Prefixes.components coarse).components.flatMap fun component =>
        component.2.labels.flatMap fun sheet => stored.get sheet) := by
  let read := fun source localSheet => identified.occurrenceEdge (occurrences.get source) localSheet
  have reordered := Fin.Bijection.component_reordering read actual.values (Prefixes.components coarse) stored.val
    (fun sheet => stored.get_eq sheet)
  have original : prepared.frameSourceEdges saved.positions =
      (List.ofFn (fun source : Fin saved.positions.length => List.ofFn (read source))).flatten := by
    apply congrArg List.flatten
    apply OfFn.Basic.ofFn_congr
    intro source
    exact OfFn.Basic.ofFn_congr fun sheet =>
      congrArg (fun occurrence => identified.occurrenceEdge occurrence sheet) (occurrences.get_eq source).symm
  have permutation := Eq.mpr (congrArg (fun value => List.Perm value
    ((Prefixes.components coarse).components.flatMap fun component =>
      component.2.labels.flatMap fun sheet => stored.get sheet)) original) reordered
  exact saved.reordering.trans (EdgeReordering.ofPerm permutation)

/-- One same stored initial-sheet word ends at its actual retained perimeter-return label.

The source table is regrouped in its original row-major order. Native
block paths use the same signed entries and corner classifications;
adjacent coarse rows join by original shared-corner identification.
Only scalar prefix and return readbacks transport endpoint labels.
-/
theorem endpoints {coarse : Prefixes actions}
    {native : Data.Vector.DependentVector (fun row => (words.get row).Prefixes)}
    (actual : Incoming words coarse native) (stored : SheetWords occurrences actual.values)
    (sheet : Fin degree.value) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish (stored.get sheet)
      (identified.cellMap (saved.anchorCorner regulars).face ((saved.anchorCorner regulars).index sheet))
      (identified.cellMap (saved.anchorCorner regulars).face
        ((saved.anchorCorner regulars).index ((Prefixes.returned coarse).forward sheet))) := by
  let indices := List.ofFn fun row : Fin saved.entries.length => row
  let step := fun row : Fin saved.entries.length =>
    Side.matching refined (regulars.get row).val (saved.entries[row.val]'row.isLt).2
  let read := fun corner : refined.Corner => fun gridSheet : Fin degree.value =>
    identified.cellMap corner.face (corner.index gridSheet)
  let block := fun (row : Fin saved.entries.length) (gridSheet : Fin degree.value) =>
    List.ofFn fun child : Fin width =>
      identified.occurrenceEdge (occurrences.get (saved.sourceIndex width width_eq row child))
        ((Fin.Bijection.along
          (fun selected : EdgeBank.Entry (refined.mesh (regulars.get row).val).vertices × Bool =>
            EdgeBank.signedMatching selected.1 selected.2)
          ((words.get row).located.entries.take child.val)).forward
            ((saved.firstCorner regulars row).label gridSheet))
  let base := point bank.ambient.xLower bank.ambient.yLower
  have lifted := Fin.Bijection.indexed_blocks_endpoints saved.entries_positive
    (fun corner : refined.Corner => corner.point) read (saved.firstCorner regulars) (saved.lastCorner regulars)
    step block OrientedEdge.start OrientedEdge.finish
    (fun first last same gridSheet => identified.corner_eq first last same gridSheet)
    (fun row gridSheet => (words.get row).source_endpoints occurrences gridSheet)
    base (corner_path (saved := saved) (regulars := regulars)) sheet
  let readSource := fun source : Fin saved.positions.length =>
    identified.occurrenceEdge (occurrences.get source) ((actual.values source).forward sheet)
  have decoded := Fin.Bijection.word_blocks width saved.entries.length saved.positions.length
    (saved.source_length width width_eq) (saved.sourceIndex width width_eq)
    (fun row child => congrArg (fun offset => offset + child.val) (Nat.mul_comm row.val width))
    (fun source localSheet => identified.occurrenceEdge (occurrences.get source) localSheet) actual.values sheet
  have rows :
      (List.ofFn fun row : Fin saved.entries.length =>
        List.ofFn fun child : Fin width => readSource (saved.sourceIndex width width_eq row child)).flatten =
      (List.ofFn fun row : Fin saved.entries.length =>
        block row ((Fin.Bijection.along step (indices.take row.val)).forward sheet)).flatten := by
    apply congrArg List.flatten
    apply OfFn.Basic.ofFn_congr
    intro row
    apply OfFn.Basic.ofFn_congr
    intro child
    let nativeStep := fun selected : EdgeBank.Entry (refined.mesh (regulars.get row).val).vertices × Bool =>
      EdgeBank.signedMatching selected.1 selected.2
    have label := (actual.source_forward row child sheet).trans
      (congrArg (Fin.Bijection.along nativeStep ((words.get row).located.entries.take child.val)).forward
        (congrArg (saved.firstCorner regulars row).label (actions.prefix_forward row.val sheet).symm))
    exact congrArg (identified.occurrenceEdge (occurrences.get (saved.sourceIndex width width_eq row child))) label
  have same : stored.get sheet =
      (List.ofFn fun row : Fin saved.entries.length =>
        block row ((Fin.Bijection.along step (indices.take row.val)).forward sheet)).flatten :=
    (stored.get_eq sheet).trans (decoded.trans rows)
  have returned := (actions.rows_forward sheet).trans (Prefixes.returned_forward coarse sheet).symm
  have actualPath := lifted.castFinish (congrArg (read (saved.anchorCorner regulars)) returned)
  exact Eq.mpr (congrArg (fun word => PathEndpoints OrientedEdge.start OrientedEdge.finish word
    (read (saved.anchorCorner regulars) sheet)
    (read (saved.anchorCorner regulars) ((Prefixes.returned coarse).forward sheet))) same) actualPath

/-- Every actual return-component word is closed at the same retained original first-corner label.

The original orbit supplies its exact ordered labels and actual return.
The supplied stored sheet words keep every mapped source occurrence and
both original endpoint root programs. No single-cycle or component-count
identification is used, including for singleton components.
-/
theorem component_endpoints {coarse : Prefixes actions}
    {native : Data.Vector.DependentVector (fun row => (words.get row).Prefixes)}
    (actual : Incoming words coarse native) (stored : SheetWords occurrences actual.values)
    (component : (base : Fin degree.value) × (Prefixes.returned coarse).Orbit base) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish
      (component.2.labels.flatMap fun sheet => stored.get sheet)
      (identified.cellMap (saved.anchorCorner regulars).face ((saved.anchorCorner regulars).index component.1))
      (identified.cellMap (saved.anchorCorner regulars).face ((saved.anchorCorner regulars).index component.1)) :=
  Fin.Bijection.orbit_endpoints (Prefixes.returned coarse)
    (fun sheet => identified.cellMap (saved.anchorCorner regulars).face ((saved.anchorCorner regulars).index sheet))
    stored.get OrientedEdge.start OrientedEdge.finish (fun sheet => endpoints actual stored sheet) component.2

end SheetWords

end WordFamilies

end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources

end PuncturedFaces.CellMeshes.Refinement.Exteriors

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
