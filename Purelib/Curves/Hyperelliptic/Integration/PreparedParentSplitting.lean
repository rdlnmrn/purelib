module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.List.Membership
import Purelib.Data.List.Append
import Purelib.Data.Nat.Multiplication
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Polynomial.Clearance.Box.Region

import Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts
import Purelib.Geometry.Rectangle.Partition.RectangularUniformGeometry
public import Purelib.Integration.Rectangular.RectangularSegmentSplitting
public import Purelib.Geometry.Rectangle.Partition.RectangularCommonMesh
public import Purelib.Curves.Hyperelliptic.Integration.Observation.PreparedFaceTracePrefixes
public import Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests
public import Purelib.Curves.Hyperelliptic.Readings.RectangularExteriorBoundary
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Geometry.Rectangle.Partition.RectangularOwnedTriangulation
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Topology.Mesh.CoordinateTriangulation
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Integration.Readings.PreparedPrimitiveRequests
import Purelib.Data.Rat.Fraction.Field
import Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic
import Purelib.Tactic.Ring
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic

open Purelib.Integration.Rectangular

open Purelib.Geometry.Rectangle.Partition

open Purelib.Roots.SquareRoot.Continuation

public section

/-!
# One common mesh for geometrically split prepared requests

The original centered parents and local requests remain the indices of the
cached splitting spine. Rational fragments obtain containing cells without
caller assignments, and all fragment endpoints are inserted into one common
mesh. Exact telescoping preserves the actual retained request sum. Analytic
comparison across successive containing cells is a separate obligation.
-/

namespace Purelib.Curves.Hyperelliptic.Integration.PreparedParentSplitting

open Purelib.Polynomial.Geometry.ClearPath.ClearSegment (pointAt_eq_line)

open Purelib.Approximation.InverseRootPolynomial (Coordinate Gaussian)
open Purelib.Data.List
open Purelib.Data.Nat

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (RequestedParents)
open Purelib.Integration.InverseModel.RectangularInverseModels (Geometry)
open Purelib.Integration.Rectangular.RectangularSegmentSplitting (GridCuts SegmentPiece SegmentSplit)
open Purelib.Geometry.Rectangle.Partition.RectangularCommonMesh.RectangularInverseModels (CommonMesh)
open Purelib.Curves.Hyperelliptic.Branches
open _root_.Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)

variable {columns rows : Nat} {geometry : Geometry columns rows}
  {genus : Nat} {curve : HyperellipticCurve genus} {differential :
    Differential genus}

open Purelib.Geometry.Rectangle.Partition in
open Purelib.Curves.Hyperelliptic.Paths in
/-- The original prepared parent's point is its exact affine endpoint interpolation. -/
theorem prepared_point_eq (parent : CenteredEdge curve differential) (parameter : Coordinate) :
    parent.edge.point parameter = PreparedSegmentCuts.point (parent.edge.point 0) (parent.edge.point 1) parameter := by
  change parent.edge.localSegment.pointAt parameter = PreparedSegmentCuts.point
    (parent.edge.localSegment.pointAt 0) (parent.edge.localSegment.pointAt 1) parameter
  rw [parent.edge.localSegment.pointAt_zero, parent.edge.localSegment.pointAt_one, PreparedSegmentCuts.point_eq_line]
  exact pointAt_eq_line
    parent.edge.localSegment parameter

/-- An ordered bank of geometric segment splits indexed by the original prepared parent list.

Each retained split keeps the exact original parent endpoint values as its segment indices. -/
inductive ParentSplits (cuts : GridCuts geometry) : List (CenteredEdge curve differential) → Type 2
  /-- The empty original parent list has no retained geometric splits. -/ | nil : ParentSplits cuts []
  /-- Retain the exact original head-parent split and dependent tail splitting bank. -/ | cons {parent : CenteredEdge
    curve differential} {rest : List (CenteredEdge curve differential)}
      (split : SegmentSplit cuts (parent.edge.point 0) (parent.edge.point 1))
      (tail : ParentSplits cuts rest) : ParentSplits cuts (parent :: rest)

constructive_injectivity ParentSplits

namespace ParentSplits

variable {cuts : GridCuts geometry}

open Purelib.Curves.Hyperelliptic.Paths in
/-- Split each original prepared parent using the retained grid cuts and exact endpoint coverage. -/
@[expose] def build (cuts : GridCuts geometry) : (parents : List (CenteredEdge curve differential)) →
    (∀ parent ∈ parents, RectangularSegmentSplitting.Geometry.Covers geometry (parent.edge.point 0) ∧
      RectangularSegmentSplitting.Geometry.Covers geometry (parent.edge.point 1)) →
      ParentSplits cuts parents
  | [], _ => .nil
  | parent :: rest, covered =>
      .cons (SegmentSplit.build cuts (parent.edge.point 0) (parent.edge.point 1)
        (covered parent List.mem_cons_self).1 (covered parent List.mem_cons_self).2)
        (build cuts rest (fun parent member => covered parent (List.mem_cons_of_mem _ member)))

/-- Read the parent-list index from the retained constructor metadata in constant work. -/
private def parentList : {parents : List (CenteredEdge curve differential)} →
    ParentSplits cuts parents → List (CenteredEdge curve differential)
  | _, .nil => []
  | _, .cons (parent := parent) (rest := rest) _ _ => parent :: rest

/-- The stored constructor metadata is the exact original parent-list index. -/
private theorem parentList_eq {parents : List (CenteredEdge curve differential)}
    (splits : ParentSplits cuts parents) : parentList splits = parents := by
  cases splits <;> rfl

/-- Prepend one original split using the supplied tail's stored parent-list metadata.

The two erased transports retain the complete tail and split unchanged.
The constructor stores the cached metadata rather than recomputing a list
expression from the parent-list type index.
-/
private def prepend {parent : CenteredEdge curve differential}
    {parents : List (CenteredEdge curve differential)}
    (split : SegmentSplit cuts (parent.edge.point 0) (parent.edge.point 1))
    (tail : ParentSplits cuts parents) : ParentSplits cuts (parent :: parents) :=
  let cached := parentList tail
  let same : cached = parents := parentList_eq tail
  let retained : ParentSplits cuts cached :=
    Eq.mp (congrArg (fun entries => ParentSplits cuts entries) same.symm) tail
  let result : ParentSplits cuts (parent :: cached) := .cons (rest := cached) split retained
  Eq.mp (congrArg (fun entries => ParentSplits cuts (parent :: entries)) same) result

/-- Prepending with cached metadata retains the entire original split and tail value. -/
private theorem prepend_eq {parent : CenteredEdge curve differential}
    {parents : List (CenteredEdge curve differential)}
    (split : SegmentSplit cuts (parent.edge.point 0) (parent.edge.point 1))
    (tail : ParentSplits cuts parents) : prepend split tail = .cons split tail := by
  cases tail <;> rfl

/-- Concatenate two retained split banks in their original parent order.

Each left head keeps its exact split payload. The empty-left branch returns
the complete supplied right bank without splitting any parent again.
-/
def append : ∀ {first second : List (CenteredEdge curve differential)},
    ParentSplits cuts first → ParentSplits cuts second → ParentSplits cuts (first ++ second)
  | _, _, .nil, second => second
  | _, _, .cons split tail, second =>
      let joined := append tail second
      prepend split joined

/-- The complete nonempty append result retains the original head and recursively joined tail. -/
private theorem append_cons {parent : CenteredEdge curve differential}
    {first second : List (CenteredEdge curve differential)}
    (split : SegmentSplit cuts (parent.edge.point 0) (parent.edge.point 1))
    (tail : ParentSplits cuts first) (right : ParentSplits cuts second) :
    (ParentSplits.cons split tail).append right = .cons split (tail.append right) :=
  prepend_eq split (tail.append right)

/-- Concatenate the original retained split-point lists in parent order. -/
@[expose] def points : {parents : List (CenteredEdge curve differential)} → ParentSplits cuts parents → List Gaussian
  | _, .nil => []
  | _, .cons split tail => split.points ++ tail.points

/-- The total original fragment count of the retained splitting bank. -/
@[expose] def pieceCount : {parents : List (CenteredEdge curve differential)} → ParentSplits cuts parents → Nat
  | _, .nil => 0
  | _, .cons split tail => split.count + tail.pieceCount

/-- Concatenation retains every original split-point occurrence in the same order.

The displayed equality preserves repeated and stationary endpoint occurrences;
no point comparison or deduplication is performed.
-/
theorem points_append {first second : List (CenteredEdge curve differential)}
    (left : ParentSplits cuts first) (right : ParentSplits cuts second) :
    (left.append right).points = left.points ++ right.points := by
  induction left with
  | nil => rfl
  | cons split tail ih =>
      rewrite [append_cons]
      change split.points ++ (tail.append right).points = (split.points ++ tail.points) ++ right.points
      exact (congrArg (fun points => split.points ++ points) ih).trans
        (Append.append_assoc split.points tail.points right.points).symm

/-- Concatenation adds the actual fragment counts of the two retained split banks. -/
theorem pieceCount_append {first second : List (CenteredEdge curve differential)}
    (left : ParentSplits cuts first) (right : ParentSplits cuts second) :
    (left.append right).pieceCount = left.pieceCount + right.pieceCount := by
  induction left with
  | nil => exact (Nat.zero_add right.pieceCount).symm
  | cons split tail ih =>
      rewrite [append_cons]
      change split.count + (tail.append right).pieceCount = (split.count + tail.pieceCount) + right.pieceCount
      exact (congrArg (fun count : Nat => split.count + count) ih).trans
        (Nat.add_assoc split.count tail.pieceCount right.pieceCount).symm

/-- The retained split-point list has exactly twice the original fragment count.

Every retained split supplies exactly two endpoint occurrences per original fragment. Concatenation composes their
displayed lengths without changing parent order or any repeated endpoint. -/
theorem points_length {parents : List (CenteredEdge curve differential)} (splits : ParentSplits cuts parents) :
    splits.points.length = 2 * splits.pieceCount := by
  induction splits with
  | nil => rfl
  | cons split tail ih =>
      change (split.points ++ tail.points).length = 2 * (split.count + tail.pieceCount)
      rw [Append.length_append, split.points_length, ih, Nat.mul_add]

/-- The retained total fragment count is bounded by the original parent count times the grid split bound.

Each original segment split retains the same grid fragment ceiling. Natural scalar addition and distributivity compose
those bounds along the exact original parent spine. -/
theorem pieceCount_le {parents : List (CenteredEdge curve differential)} (splits : ParentSplits cuts parents) :
    splits.pieceCount ≤ parents.length * (columns + rows + 5) := by
  induction splits with
  | nil => exact Nat.zero_le _
  | cons split tail ih =>
      change split.count + tail.pieceCount ≤ (_ + 1) * _
      rw [Multiplication.right_distrib, Nat.one_mul]
      exact (Nat.add_le_add split.count_le ih).trans_eq (Nat.add_comm _ _)

/-- A specific retained split occurrence in the original dependent splitting bank.

Repeated original parents retain distinct positions; membership preserves the exact split and spine without owner
equality tests. -/
inductive Member {parent : CenteredEdge curve differential}
    (split : SegmentSplit cuts (parent.edge.point 0) (parent.edge.point 1)) :
    {parents : List (CenteredEdge curve differential)} → ParentSplits cuts parents → Prop
  /-- The selected original split is the retained head occurrence. -/ | here {rest : List (CenteredEdge curve
    differential)} (tail : ParentSplits cuts rest) : Member split (.cons split tail)
  /-- The selected original split occurs in the retained tail after the exact head split. -/ | there {head :
    CenteredEdge curve differential} {rest : List (CenteredEdge curve differential)}
      (first : SegmentSplit cuts (head.edge.point 0) (head.edge.point 1)) {tail : ParentSplits cuts rest}
      (member : Member split tail) : Member split (.cons first tail)

namespace Member

variable {parent : CenteredEdge curve differential}
variable {split : SegmentSplit cuts (parent.edge.point 0) (parent.edge.point 1)}

/-- A retained left split occurrence remains that same split after concatenation. -/
theorem append_left {first second : List (CenteredEdge curve differential)}
    {left : ParentSplits cuts first} (member : Member split left) (right : ParentSplits cuts second) :
    Member split (left.append right) := by
  induction member with
  | here tail =>
      rewrite [append_cons]
      exact .here (tail.append right)
  | there head member ih =>
      rewrite [append_cons]
      exact .there head ih

/-- A retained right split occurrence remains that same split after the entire left bank. -/
theorem append_right {first second : List (CenteredEdge curve differential)}
    (left : ParentSplits cuts first) {right : ParentSplits cuts second} (member : Member split right) :
    Member split (left.append right) := by
  induction left with
  | nil => exact member
  | cons head tail ih =>
      rewrite [append_cons]
      exact .there head ih

end Member

/-- A point in a retained split occurrence belongs to the exact complete split-point list. -/
theorem point_mem {parents : List (CenteredEdge curve differential)} {splits : ParentSplits cuts parents}
    {parent : CenteredEdge curve differential} {split : SegmentSplit cuts (parent.edge.point 0) (parent.edge.point 1)}
    (member : Member split splits) {point : Gaussian} (present : point ∈ split.points) : point ∈ splits.points := by
  induction member with
  | here => exact List.mem_append_left _ present
  | there first member ih => exact List.mem_append_right _ ih

/-- Read the original request-polynomial increments at the exact retained fragment endpoints. -/
@[expose] def increments {count : Nat} {target : Coordinate} :
    {parents : List (CenteredEdge curve differential)} → ParentSplits cuts parents →
      RequestedParents count target parents → List Gaussian
  | _, .nil, .nil => []
  | _, .cons split tail, .cons request requests =>
      split.pieces.map (fun piece => request.request.model.primitive.value.eval piece.lastPoint -
        request.request.model.primitive.value.eval piece.firstPoint) ++ tail.increments requests

/-- The retained fragment increment list has exactly the original total piece count.

Each original fragment contributes one increment evaluated at its retained endpoints. The same split-piece cache and
dependent request tail determine the displayed list count. -/
theorem increments_length {parents : List (CenteredEdge curve differential)} (splits : ParentSplits cuts parents)
    {count : Nat} {target : Coordinate} (requests : RequestedParents count target parents) :
    (splits.increments requests).length = splits.pieceCount := by
  induction splits with
  | nil => cases requests; rfl
  | cons split tail ih =>
      cases requests with
      | cons request requests =>
          rw [increments, Append.length_append, Map.length_map, ih, pieceCount, split.count_eq]

open Purelib.Data.Gaussian in
/-- Geometric splitting preserves the exact original request-bank primitive sum.

Each original polynomial telescopes over its own retained segment split, preserving parent order and all cached request
owners. -/
theorem sum_eq {parents : List (CenteredEdge curve differential)} (splits : ParentSplits cuts parents)
    {count : Nat} {target : Coordinate} (requests : RequestedParents count target parents) :
    gaussianSum (splits.increments requests) = gaussianSum
      requests.increments
      := by
  have sumAppend (first last : List Gaussian) : gaussianSum (first ++ last) =
    gaussianSum first + gaussianSum last := by
    induction first with
    | nil =>
        change gaussianSum last = 0 + gaussianSum last;
        ring1
    | cons first rest ih =>
        change first + gaussianSum (rest ++ last) = (first +
          gaussianSum rest) +
          gaussianSum last
        rw [ih]
        ring1
  induction splits with
  | nil => cases requests; rfl
  | cons split tail ih =>
      cases requests with
      | cons request requests =>
          rw [increments, sumAppend, split.telescope, ih]
          rfl

end ParentSplits

namespace Geometry

/-- Membership in an original row and its row list gives membership in their flattening.

Structural row membership selects its exact original occurrence. Append membership transports that same point occurrence
into the displayed flattening without selecting a new row. -/
private theorem flatten_member {Alpha : Type*} {rows : List (List Alpha)} {row : List Alpha} {point : Alpha}
    (member : row ∈ rows) (present : point ∈ row) : point ∈ rows.flatten := by
  induction rows with
  | nil => exact (List.not_mem_nil member).elim
  | cons first rest ih =>
      rcases Membership.mem_cons.mp member with rfl | member
      · exact List.mem_append_left _ present
      · exact List.mem_append_right _ (ih member)

open Purelib.Curves.Hyperelliptic.Readings in
/-- Every bounded original column and row pair occurs in the retained all-cell list.

The original column and row witnesses occur in their unchanged bounded-function tables. Their actual row occurrence
supplies the same indexed pair in the displayed row-major flattening. -/
theorem allCells_mem (geometry : Geometry columns rows) (column : Fin (columns + 1)) (row : Fin (rows + 1)) :
    (column, row) ∈ (RectangularExteriorBoundary.Geometry.allCells geometry) :=
  flatten_member (row := List.ofFn fun row => (column, row)) (OfFn.Basic.mem_ofFn.mpr ⟨column, rfl⟩)
    (OfFn.Basic.mem_ofFn.mpr ⟨row, rfl⟩)

end Geometry

open Purelib.Geometry.Rectangle.Partition in
open Purelib.Curves.Hyperelliptic.Readings in
/-- One original common mesh containing all retained split endpoints and supplied extra points.

The exact point-cache equation preserves parent order and extras, and the mesh remains indexed by that cache and the
complete original cell selection. -/
structure PreparedSplitMesh (cuts : GridCuts geometry) (parents : List (CenteredEdge curve differential))
    (extra : List Gaussian := []) where
  /-- The retained dependent splitting bank indexed by the original parents. -/ splits : ParentSplits cuts parents
  /-- The cached original split endpoints followed by supplied extra points. -/ points : List Gaussian
  /-- The point cache equals the exact retained split list concatenated with the original extras. -/ points_eq : points
    = splits.points ++ extra
  /-- The original common mesh on all cells containing the exact retained point cache. -/ mesh :
    CommonMesh geometry (RectangularExteriorBoundary.Geometry.allCells
    geometry) points

constructive_injectivity PreparedSplitMesh

namespace PreparedSplitMesh

variable {cuts : GridCuts geometry} {parents : List (CenteredEdge curve differential)} {extra : List Gaussian}

open Purelib.Geometry.Rectangle.Partition in
open Purelib.Curves.Hyperelliptic.Paths in
open Purelib.Curves.Hyperelliptic.Readings in
/-- Cache retained split endpoints with supplied extras and build their exact common mesh.

A supplied original splitting bank is consumed directly. Omitting it runs
its original parent splitter once, with the same exact former result.
-/
@[expose] def build (cuts : GridCuts geometry) (parents : List (CenteredEdge curve differential))
    (covered : ∀ parent ∈ parents, RectangularSegmentSplitting.Geometry.Covers geometry (parent.edge.point 0) ∧
      RectangularSegmentSplitting.Geometry.Covers geometry (parent.edge.point 1))
    (extra : List Gaussian := [])
    (splits : ParentSplits cuts parents := ParentSplits.build cuts parents covered) :
    PreparedSplitMesh cuts parents extra :=
  let points := splits.points ++ extra
  ⟨splits, points, rfl, CommonMesh.build geometry
    (RectangularExteriorBoundary.Geometry.allCells geometry) points⟩

open Purelib.Curves.Hyperelliptic.Integration in
open Purelib.Geometry.Rational in
open Purelib.Geometry.Rectangle.Partition in
open Purelib.Polynomial in
open Purelib.Polynomial.Clearance.Box in
open Purelib.Curves.Hyperelliptic.Integration in
open Purelib.Curves.Hyperelliptic.Paths in
/-- Build the common split mesh from original traced-parent membership and cleared-box containment.

The retained trace's parent-lineage evidence supplies endpoint coverage on the original uniform geometry; the exact
parent list and extra points remain unchanged. -/
@[expose] def ofTraced {box : Box} (proper : box.Proper) (steps : Nat)
    (cuts : GridCuts (RectangularUniformGeometry.uniform box proper steps))
    (clearance : Region.RegionClearance curve.polynomial box)
    {ambient : Box} {base finish : Gaussian}
    {source : SquareRootContinuationChain.Owner (curve.polynomial.eval base)}
    {path : Geometry.ClearPath curve.polynomial ambient base finish}
    (traced : PreparedPathTrace.TracedPath path source) (inside : Geometry.ClearPath.InBox box path)
    (sheet : Fin 2) (parents : List (CenteredEdge curve differential))
    (membership : ∀ parent ∈ parents, parent ∈
      (PreparedDirectDyadicRefinements.CenteredPathChain.ofPreparedPath curve differential sheet
        traced.prepared).parents)
    (extra : List Gaussian := []) : PreparedSplitMesh cuts parents extra :=
  build cuts parents (fun parent member => by
    have reached := Observation.PreparedFaceTracePrefixes.traced_parent_reached clearance differential sheet
      traced inside parent (membership parent member)
    exact ⟨RectangularSegmentSplitting.Geometry.uniform_covers box proper steps reached.first_inside,
      RectangularSegmentSplitting.Geometry.uniform_covers box proper steps reached.last_inside⟩) extra

/-- The retained common point cache is bounded by twice the original grid fragment bound plus the extra count.

The exact point-cache equation contains the original split endpoints followed by the supplied extras. Their retained
lengths and fragment ceiling bound that same cached list. -/
theorem points_length_le (mesh : PreparedSplitMesh cuts parents extra) :
    mesh.points.length ≤ 2 * (parents.length * (columns + rows + 5)) + extra.length := by
  have lengthEq := congrArg List.length mesh.points_eq
  rw [Append.length_append, mesh.splits.points_length] at lengthEq
  rw [lengthEq]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 mesh.splits.pieceCount_le) _

open Purelib.Curves.Hyperelliptic.Readings in
/-- The original common mesh's triangle count is bounded by its retained cell and point counts. -/
theorem count_le (mesh : PreparedSplitMesh cuts parents extra) :
    mesh.mesh.triangleCount ≤ 2 * ((RectangularExteriorBoundary.Geometry.allCells geometry).length *
      ((2 * (parents.length * (columns + rows + 5)) + extra.length + 1) *
        (2 * (parents.length * (columns + rows + 5)) + extra.length + 1))) := by
  apply mesh.mesh.count_le.trans
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  exact Nat.mul_le_mul (Nat.add_le_add_right mesh.points_length_le 1) (Nat.add_le_add_right mesh.points_length_le 1)

/-- Original common-mesh vertex indices for the exact endpoints of a retained fragment.

Both bounded indices refer to the original shared mesh vertex cache. Their coordinate equations retain the exact
fragment endpoints and its original nominal segment indices. -/
structure Contact (mesh : PreparedSplitMesh cuts parents extra)
    {first last : Gaussian} (piece : SegmentPiece geometry first last) where
  /-- The retained common-mesh vertex index of the original fragment start. -/ first : Fin
    mesh.mesh.surface.mesh.vertices.length
  /-- The retained common-mesh vertex index of the original fragment finish. -/ last : Fin
    mesh.mesh.surface.mesh.vertices.length
  /-- The first retained mesh coordinate equals the exact original fragment start. -/ first_eq :
    mesh.mesh.surface.mesh.coordinate first = piece.firstPoint
  /-- The last retained mesh coordinate equals the exact original fragment finish. -/ last_eq :
    mesh.mesh.surface.mesh.coordinate last = piece.lastPoint

constructive_injectivity Contact

/-- Locate a retained fragment's original endpoints in the exact common mesh.

Spine membership supplies the original point-cache membership, and the fragment's retained cell indices supply
containment for both lookups. -/
@[expose] def contact (mesh : PreparedSplitMesh cuts parents extra)
    {parent : CenteredEdge curve differential} {split : SegmentSplit cuts (parent.edge.point 0) (parent.edge.point 1)}
    (member : ParentSplits.Member split mesh.splits)
    (piece : SegmentPiece geometry (parent.edge.point 0) (parent.edge.point 1)) (present : piece ∈ split.pieces) :
    Contact mesh piece :=
  let endpoints := split.points_mem present
  have firstMember : piece.firstPoint ∈ mesh.points := by
    rw [mesh.points_eq]
    exact List.mem_append_left _ (ParentSplits.point_mem member endpoints.1)
  have lastMember : piece.lastPoint ∈ mesh.points := by
    rw [mesh.points_eq]
    exact List.mem_append_left _ (ParentSplits.point_mem member endpoints.2)
  let first := mesh.mesh.lookup piece.firstPoint firstMember piece.column piece.row
    (Geometry.allCells_mem geometry piece.column piece.row) piece.first_inside
  let last := mesh.mesh.lookup piece.lastPoint lastMember piece.column piece.row
    (Geometry.allCells_mem geometry piece.column piece.row) piece.last_inside
  ⟨first.index, last.index, first.coordinate_eq, last.coordinate_eq⟩

end PreparedSplitMesh

end Purelib.Curves.Hyperelliptic.Integration.PreparedParentSplitting
