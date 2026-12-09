module

meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Fin.Product.Code
public import Purelib.Data.Nat.Positive
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Geometry.Grid.FromStates

import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Riemann.Topology.SquareRootContinuationChain
public import Purelib.RootIsolation.SquareRoot.Grid.RootFrames
public import Purelib.Topology.Mesh.CoordinateTriangulation
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Riemann.Paths.OwnerTraceReadings
import Purelib.Riemann.RootContinuation.RootOwnerFrames

open Purelib.RootIsolation.SquareRoot

open Purelib.Polynomial.Geometry

public section

/-!
# Shared vertex indices over retained grid coordinates

A base coordinate uses its first retained occurrence. A positive sheet
count gives the product index `sheets * baseIndex + sheet`, preserving both
original bounded coordinates. The coordinate bank is pure finite geometry:
constructing it never runs root isolation or path preparation. The original
two-owner operations specialize the same finite product construction.
-/

namespace Purelib.RootIsolation.SquareRoot.Grid.LiftedVertices
open Purelib.Data

open Purelib.Geometry.Rational

open Purelib.Polynomial

open Purelib

open Purelib.RootIsolation
open Purelib.Data.Fin.Product

open Purelib.Data.Gaussian.Basic (point)

namespace SheetIndex

/-- Encode a base vertex and sheet as the bounded index `2 * base + sheet`.

The supplied base and sheet bounds prove that the result lies in twice the
retained coordinate count, preserving both finite indices. -/
@[expose] def encode {count : Nat} (base : Fin count) (sheet : Fin 2) : Fin (2 * count) :=
  Code.encode base sheet

/-- Decode the retained base vertex index by division by two. -/
@[expose] def base {count : Nat} (index : Fin (2 * count)) : Fin count :=
  Code.first (by decide) index

/-- Decode the retained sheet index by remainder modulo two. -/
@[expose] def sheet {count : Nat} (index : Fin (2 * count)) : Fin 2 :=
  Code.second (by decide) index

/-- Decoding an encoded lifted index recovers its original base vertex. -/
theorem base_encode {count : Nat} (index : Fin count) (sheet : Fin 2) : base
  (SheetIndex.encode index sheet) = index :=
  Code.first_encode (by decide) index sheet

/-- Decoding an encoded lifted index recovers its original sheet. -/
theorem sheet_encode {count : Nat} (index : Fin count) (sheet : Fin 2) : SheetIndex.sheet
  (SheetIndex.encode index sheet) = sheet :=
  Code.second_encode (by decide) index sheet

/-- Re-encoding the base and sheet of a lifted index recovers that exact index.

The quotient and remainder by two retain the supplied index's scalar value;
the original finite bound remains attached to the reconstructed index. -/
theorem encode_decode {count : Nat} (index : Fin (2 * count)) : SheetIndex.encode (base
  index) (sheet index) = index := Code.encode_decode (by decide) index

end SheetIndex

variable {polynomial : ClearPath.GaussianPolynomial} {ambient : Box}

set_option genInjectivity false in
/-- A finite coordinate bank with exact two-way grid coverage.

The retained coordinate list contains every grid vertex and only grid vertices.
Its order determines the first-occurrence base index shared by every sheet. -/
structure VertexBank (grid : Grid.ClearGrid polynomial ambient) where
  /-- The retained finite list of Gaussian base coordinates. -/ coordinates : List Gaussian.Basic.Canonical
  /-- Every actual grid vertex occurs in the retained coordinate list. -/ covers : ∀ point,
    Grid.FromStates.ContainsVertex grid point → point ∈ coordinates
  /-- Every retained coordinate is an actual vertex of the original grid. -/ onGrid : ∀ point ∈ coordinates,
    Grid.FromStates.ContainsVertex grid point

constructive_injectivity VertexBank

namespace VertexBank

variable {grid : Grid.ClearGrid polynomial ambient}

/-- Build a coordinate bank by traversing the Cartesian product of the original grid's vertical and horizontal lines.

The two coverage proofs retain this exact list; constructing the bank performs no root preparation. -/
@[expose] def build (grid : Grid.ClearGrid polynomial ambient) :
  VertexBank
  grid := by
  let coordinates := grid.vertical.flatMap fun vertical =>
    grid.horizontal.map fun horizontal => point vertical.coordinate horizontal.coordinate
  refine ⟨coordinates, ?_, ?_⟩
  · intro base member
    rcases Data.List.Map.mem_map.mp member.1 with ⟨vertical, verticalMember, verticalEq⟩
    rcases Data.List.Map.mem_map.mp member.2 with ⟨horizontal, horizontalMember, horizontalEq⟩
    exact Data.List.Flatten.mem_flatMap.mpr ⟨vertical, verticalMember,
      Data.List.Map.mem_map.mpr ⟨horizontal, horizontalMember, Gaussian.Basic.ext verticalEq horizontalEq⟩⟩
  · intro base member
    rcases Data.List.Flatten.mem_flatMap.mp member with ⟨vertical, verticalMember, member⟩
    rcases Data.List.Map.mem_map.mp member with ⟨horizontal, horizontalMember, equal⟩
    cases equal
    exact ⟨Data.List.Map.mem_map_of_mem verticalMember, Data.List.Map.mem_map_of_mem horizontalMember⟩

/-- The positive sheet count times the same original retained coordinate-list length. -/
@[expose] def liftedCount (vertices : Grid.LiftedVertices.VertexBank grid)
    (degree : Nat.Positive.RootDegree) : Nat := degree.value * vertices.coordinates.length

/-- Read the same original base coordinate from a positive-count lifted product index. -/
@[expose] def liftedCoordinate (vertices : Grid.LiftedVertices.VertexBank grid)
    (degree : Nat.Positive.RootDegree) (index : Fin (vertices.liftedCount degree)) : Gaussian.Basic.Canonical :=
  Topology.Mesh.CoordinateTriangulation.vertexAt vertices.coordinates (Code.first degree.positive index)

/-- Read the original bounded sheet coordinate from the same lifted product index. -/
@[expose] def liftedSheet (vertices : Grid.LiftedVertices.VertexBank grid)
    (degree : Nat.Positive.RootDegree) (index : Fin (vertices.liftedCount degree)) : Fin degree.value :=
  Code.second degree.positive index

/-- Pair an original grid point's first retained occurrence with its supplied positive-count sheet index. -/
@[expose] def liftedIndex (vertices : Grid.LiftedVertices.VertexBank grid)
    (degree : Nat.Positive.RootDegree) (point : Gaussian.Basic.Canonical)
    (member : Grid.FromStates.ContainsVertex grid point) (sheet : Fin degree.value) :
    Fin (vertices.liftedCount degree) :=
  Code.encode (Topology.Mesh.CoordinateTriangulation.lookupVertex point
    vertices.coordinates (vertices.covers point member)).index sheet

/-- Equal original points and sheet labels have the same bounded lifted index.

Both membership witnesses belong to the same retained grid and coordinate
bank. Transporting their point identity preserves the original lookup.
-/
theorem liftedIndex_congr (vertices : Grid.LiftedVertices.VertexBank grid)
    (degree : Nat.Positive.RootDegree) {first last : Gaussian.Basic.Canonical} (samePoint : first = last)
    (firstMember : Grid.FromStates.ContainsVertex grid first)
    (lastMember : Grid.FromStates.ContainsVertex grid last)
    {firstSheet lastSheet : Fin degree.value} (sameSheet : firstSheet = lastSheet) :
    vertices.liftedIndex degree first firstMember firstSheet =
      vertices.liftedIndex degree last lastMember lastSheet := by
  cases samePoint
  cases sameSheet
  rfl

/-- A lifted product index reads back its same original base point. -/
theorem liftedCoordinate_index (vertices : Grid.LiftedVertices.VertexBank grid)
    (degree : Nat.Positive.RootDegree) (point : Gaussian.Basic.Canonical)
    (member : Grid.FromStates.ContainsVertex grid point) (sheet : Fin degree.value) :
    vertices.liftedCoordinate degree (vertices.liftedIndex degree point member sheet) = point := by
  rewrite [liftedCoordinate, liftedIndex, Code.first_encode]
  exact (Topology.Mesh.CoordinateTriangulation.lookupVertex point vertices.coordinates
    (vertices.covers point member)).coordinate_eq

/-- A lifted product index retains its same original bounded sheet label. -/
theorem liftedSheet_index (vertices : Grid.LiftedVertices.VertexBank grid)
    (degree : Nat.Positive.RootDegree) (point : Gaussian.Basic.Canonical)
    (member : Grid.FromStates.ContainsVertex grid point) (sheet : Fin degree.value) :
    vertices.liftedSheet degree (vertices.liftedIndex degree point member sheet) = sheet :=
  Code.second_encode degree.positive _ _

/-- Every lifted product index reads an actual vertex of the same original grid. -/
theorem liftedCoordinate_onGrid (vertices : Grid.LiftedVertices.VertexBank grid)
    (degree : Nat.Positive.RootDegree) (index : Fin (vertices.liftedCount degree)) :
    Grid.FromStates.ContainsVertex grid (vertices.liftedCoordinate degree index) :=
  vertices.onGrid _ (by
    change vertices.coordinates[(Code.first degree.positive index).val]'(Code.first degree.positive index).isLt ∈
      vertices.coordinates
    exact List.getElem_mem (Code.first degree.positive index).isLt)

/-- Distinct original sheet labels remain distinct lifted indices above the same base point. -/
theorem liftedIndex_same_sheet (vertices : Grid.LiftedVertices.VertexBank grid)
    (degree : Nat.Positive.RootDegree) (point : Gaussian.Basic.Canonical)
    (member : Grid.FromStates.ContainsVertex grid point) (first last : Fin degree.value)
    (same : vertices.liftedIndex degree point member first = vertices.liftedIndex degree point member last) :
    first = last :=
  (vertices.liftedSheet_index degree point member first).symm.trans
    ((congrArg (vertices.liftedSheet degree) same).trans (vertices.liftedSheet_index degree point member last))

/-- Twice the retained coordinate-list length, accounting for both sheets at every base entry. -/
@[expose] def count (vertices : VertexBank grid) : Nat :=
  vertices.liftedCount ⟨2, by decide⟩

/-- Read the base coordinate stored at a lifted index. -/
@[expose] def coordinate (vertices : VertexBank grid) (index : Fin vertices.count) :
  Gaussian.Basic.Canonical :=
  vertices.liftedCoordinate ⟨2, by decide⟩ index

/-- Read the sheet retained by a lifted index. -/
@[expose] def sheet (vertices : VertexBank grid) (index : Fin vertices.count) : Fin 2 :=
  vertices.liftedSheet ⟨2, by decide⟩ index

/-- Find the first retained occurrence of a grid point and pair it with its sheet.

The lookup consumes the cached coordinate list and its coverage witness.
Encoding its retained position preserves the separately supplied sheet. -/
@[expose] def index (vertices : VertexBank grid) (point : Gaussian.Basic.Canonical)
  (member : Grid.FromStates.ContainsVertex grid point) (sheet : Fin 2) : Fin vertices.count :=
  vertices.liftedIndex ⟨2, by decide⟩ point member sheet

/-- The lifted index computed for a grid point reads back that exact point.

Decoding recovers the first retained base position, whose cached coordinate
is identified by the original lookup certificate. -/
theorem coordinate_index (vertices : VertexBank grid) (point : Gaussian.Basic.Canonical)
  (member : Grid.FromStates.ContainsVertex grid point) (sheet : Fin 2) :
    vertices.coordinate (vertices.index point member sheet) = point :=
  vertices.liftedCoordinate_index ⟨2, by decide⟩ point member sheet

/-- The lifted index computed for a grid point retains the supplied sheet. -/
theorem sheet_index (vertices : VertexBank grid) (point : Gaussian.Basic.Canonical)
  (member : Grid.FromStates.ContainsVertex grid point) (sheet : Fin 2) :
    vertices.sheet (vertices.index point member sheet) = sheet :=
  vertices.liftedSheet_index ⟨2, by decide⟩ point member sheet

/-- Distinct sheets remain distinct indices above the same rational base point.

Reading back the sheet from the retained lifted index identifies the supplied
sheet, so coordinate deduplication keeps the two sheet occurrences separate. -/
theorem index_same_sheet (vertices : VertexBank grid) (point : Gaussian.Basic.Canonical)
  (member : Grid.FromStates.ContainsVertex grid point)
    (first second : Fin 2) (equal : vertices.index point member first = vertices.index point member second) : first =
      second :=
  (vertices.sheet_index point member first).symm.trans ((congrArg vertices.sheet equal).trans (vertices.sheet_index
    point member second))

/-- The coordinate read at every lifted index is an actual original-grid vertex. -/
theorem coordinate_onGrid (vertices : VertexBank grid) (index : Fin vertices.count) :
  Grid.FromStates.ContainsVertex grid (vertices.coordinate index) :=
  vertices.liftedCoordinate_onGrid ⟨2, by decide⟩ index

/-- Every lifted index names its actual cached root occurrence.

The coordinate readback supplies the original grid-vertex witness to the
retained root frame, which selects the owner at the retained sheet. -/
@[expose] def owner (vertices : VertexBank grid) (frames :
  RootFrames grid) (index : Fin vertices.count) :
    Riemann.Topology.SquareRootContinuationChain.Owner (polynomial.eval (vertices.coordinate index)) :=
  (frames.frameAt _ (vertices.coordinate_onGrid index)).owners (vertices.sheet index)

/-- The original vertex lookup reads the whole owner from the SAME retained frame and sheet.

The coordinate and sheet readbacks reindex the original frame lookup.
No comparison between independently acquired owners is inferred from a
coordinate equality.
-/
theorem owner_index_heq (vertices : VertexBank grid) (frames : RootFrames grid)
    (point : Gaussian.Basic.Canonical) (member : Grid.FromStates.ContainsVertex grid point) (sheet : Fin 2) :
    HEq (vertices.owner frames (vertices.index point member sheet))
      ((frames.frameAt point member).owners sheet) := by
  unfold VertexBank.owner
  rewrite [VertexBank.sheet_index]
  have owners : ∀ first last (left : Grid.FromStates.ContainsVertex grid first)
      (right : Grid.FromStates.ContainsVertex grid last), first = last →
      HEq ((frames.frameAt first left).owners sheet) ((frames.frameAt last right).owners sheet) := by
    intro first last left right equal
    cases equal
    rfl
  exact owners _ _ _ _ (vertices.coordinate_index point member sheet)

end VertexBank

end Purelib.RootIsolation.SquareRoot.Grid.LiftedVertices
