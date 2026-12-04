module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialChordCoverage
public import Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
import Purelib.Data.Fin
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! # The original whole radial-grid fan used for planar clipping -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation

open Purelib.Data.Fin (divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
variable {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
variable {seed : FaceLift prepared index weights} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
variable {original : CurvatureObservation seed spatialDepth extraDepth quarter}

/-- Lift a retained suffix-row index back to its unchanged original radial row. -/
@[expose] public def originalRow {count : Nat} (skipped : Nat) (row : Fin (count - skipped)) : Fin count :=
  ⟨skipped + row.val, by have bound := row.isLt; omega0⟩

set_option genInjectivity false in
/-- Store the original projected corners once for a suffix of the original radial rows at one common bracket depth.

The original row is obtained by adding the retained skipped-row count.
The selected cells include ones meeting a target edge, so the planar clipping
step cuts their actual projected triangles while keeping their original data.
-/
public structure ProjectedFanBank (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (depth : Nat) (rowSkip : Nat := 0) where
  /-- Original four-corner readings materialized once in row-major radial order. -/
  corners : DependentVector (fun address : Fin ((original.cells.length - rowSkip) * original.cells.length) =>
    CornerCrossings original (originalRow rowSkip (divNat address)) (modNat address) depth)
  /-- Each read is the original retained sample at the displayed common bracket depth. -/
  corners_eq : ∀ address, corners.get address =
    CornerCrossings.build original (originalRow rowSkip (divNat address)) (modNat address) depth

namespace ProjectedFanBank

variable {depth rowSkip : Nat}

/-- Materialize the retained original radial rows at a common bracket depth. -/
public def build (original : CurvatureObservation seed spatialDepth extraDepth quarter) (depth : Nat)
    (rowSkip : Nat := 0) : ProjectedFanBank original depth rowSkip :=
  let read := fun address : Fin ((original.cells.length - rowSkip) * original.cells.length) =>
    CornerCrossings.build original (originalRow rowSkip (divNat address)) (modNat address) depth
  ⟨DependentVector.ofFn read, DependentVector.ofFn_get read⟩

/-- Read the one stored corner bank at its retained row and column with its exact original indices. -/
public def cellCorners (saved : ProjectedFanBank original depth rowSkip)
    (row : Fin (original.cells.length - rowSkip)) (column : Fin original.cells.length) :
    CornerCrossings original (originalRow rowSkip row) column depth :=
  let cell := Fin.mkDivMod row column
  let same : CornerCrossings original (originalRow rowSkip (divNat cell)) (modNat cell) depth =
      CornerCrossings original (originalRow rowSkip row) column depth := by
    dsimp only [cell]
    rw [divNat_mkDivMod, modNat_mkDivMod]
  same ▸ saved.corners.get cell

/-- Transport a computed original corner bank along equal original row and column indices. -/
private theorem cast_cornerCrossings {row first : Fin original.cells.length}
    {column last : Fin original.cells.length} (rowEq : row = first) (columnEq : column = last)
    (same : CornerCrossings original row column depth = CornerCrossings original first last depth) :
    (same ▸ CornerCrossings.build original row column depth) = CornerCrossings.build original first last depth := by
  cases rowEq
  cases columnEq
  rfl

/-- A retained corner lookup reads the original radial cell sampled at the shared depth. -/
public theorem cellCorners_eq (saved : ProjectedFanBank original depth rowSkip)
    (row : Fin (original.cells.length - rowSkip)) (column : Fin original.cells.length) :
    saved.cellCorners row column = CornerCrossings.build original (originalRow rowSkip row) column depth := by
  dsimp only [cellCorners]
  rw [saved.corners_eq]
  exact cast_cornerCrossings
    (congrArg (originalRow rowSkip) (divNat_mkDivMod row column)) (modNat_mkDivMod row column) _

/-- The original radial row, column and perimeter slot determine one source triangle occurrence. -/
@[expose] public def address (row : Fin (original.cells.length - rowSkip)) (column : Fin original.cells.length)
    (slot : Fin 4) :
    Fin (((original.cells.length - rowSkip) * original.cells.length) * 4) :=
  Fin.mkDivMod (Fin.mkDivMod row column) slot

/-- Read one actual projected triangle in its original radial order. -/
public def triangle (saved : ProjectedFanBank original depth rowSkip)
    (face : Fin (((original.cells.length - rowSkip) * original.cells.length) * 4)) : CoordinateTriangle :=
  (saved.corners.get (divNat face)).projectedTriangle (modNat face)

/-- The flattened source triangle at an original address has exactly its original projected coordinates. -/
public theorem triangle_at (saved : ProjectedFanBank original depth rowSkip)
    (row : Fin (original.cells.length - rowSkip)) (column : Fin original.cells.length) (slot : Fin 4) :
    saved.triangle (address row column slot) =
      (CornerCrossings.build original (originalRow rowSkip row) column depth).projectedTriangle slot := by
  unfold triangle address
  rw [saved.corners_eq, divNat_mkDivMod, modNat_mkDivMod, divNat_mkDivMod, modNat_mkDivMod]

/-- Keep the original triangle's face index and its cyclic side as a distinct occurrence. -/
public def side (saved : ProjectedFanBank original depth rowSkip)
    (face : Fin (((original.cells.length - rowSkip) * original.cells.length) * 4)) (slot : Fin 3) :
    IndexedSide (List.ofFn saved.triangle) :=
  IncidenceBoundary.faceSide ⟨face.val, OfFn.Basic.length_ofFn.symm ▸ face.isLt⟩ slot

/-- The side carries precisely its original radial face index and original cyclic corner. -/
public theorem side_index (saved : ProjectedFanBank original depth rowSkip)
    (face : Fin (((original.cells.length - rowSkip) * original.cells.length) * 4)) (slot : Fin 3) :
    (saved.side face slot).val.source.val = face.val ∧ (saved.side face slot).val.first = slot := ⟨rfl, rfl⟩

/-- The original side occurrence reads its original projected endpoints in cyclic order. -/
public theorem side_coordinates (saved : ProjectedFanBank original depth rowSkip)
    (face : Fin (((original.cells.length - rowSkip) * original.cells.length) * 4)) (slot : Fin 3) :
    sourceCoordinates (List.ofFn saved.triangle) (saved.side face slot).val =
      coordinateSide (saved.triangle face) slot :=
  (saved.side face slot).coordinates.trans
    (congrArg (fun triangle => coordinateSide triangle slot) (OfFn.Basic.getElem_ofFn saved.triangle face _))

/-- Consecutive triangles at one original cell have opposite readings on the shared spoke. -/
public theorem spoke_reversed (saved : ProjectedFanBank original depth rowSkip)
    (row : Fin (original.cells.length - rowSkip)) (column : Fin original.cells.length) (slot : Fin 4) :
    sourceCoordinates (List.ofFn saved.triangle) (saved.side (address row column slot) 2).val =
      (sourceCoordinates (List.ofFn saved.triangle)
        (saved.side (address row column (CornerCrossings.next slot)) 0).val).swap := by
  rw [saved.side_coordinates, saved.side_coordinates, saved.triangle_at, saved.triangle_at]
  exact (CornerCrossings.build original (originalRow rowSkip row) column depth).projectedSpokes_reverse slot

/-- Original horizontal neighbors have opposite readings on their shared source sides. -/
public theorem horizontal_reversed (saved : ProjectedFanBank original depth rowSkip)
    (row : Fin (original.cells.length - rowSkip)) (column : Fin original.cells.length)
    (adjacent : row.val + 1 < original.cells.length - rowSkip) :
    let nextRow : Fin (original.cells.length - rowSkip) := ⟨row.val + 1, adjacent⟩
    sourceCoordinates (List.ofFn saved.triangle) (saved.side (address row column 1) 1).val =
      (sourceCoordinates (List.ofFn saved.triangle) (saved.side (address nextRow column 3) 1).val).swap := by
  dsimp only
  rw [saved.side_coordinates, saved.side_coordinates, saved.triangle_at, saved.triangle_at]
  let nextRow : Fin (original.cells.length - rowSkip) := ⟨row.val + 1, adjacent⟩
  have originalAdjacent : (originalRow rowSkip row).val + 1 < original.cells.length :=
    (originalRow rowSkip nextRow).isLt
  exact CornerCrossings.horizontal_projectedSides_reverse original (originalRow rowSkip row) column
    originalAdjacent depth

/-- Original vertical neighbors have opposite readings on their shared source sides. -/
public theorem vertical_reversed (saved : ProjectedFanBank original depth rowSkip)
    (row : Fin (original.cells.length - rowSkip)) (column : Fin original.cells.length)
    (adjacent : column.val + 1 < original.cells.length) :
    let nextColumn : Fin original.cells.length := ⟨column.val + 1, adjacent⟩
    sourceCoordinates (List.ofFn saved.triangle) (saved.side (address row column 2) 1).val =
      (sourceCoordinates (List.ofFn saved.triangle) (saved.side (address row nextColumn 0) 1).val).swap := by
  dsimp only
  rw [saved.side_coordinates, saved.side_coordinates, saved.triangle_at, saved.triangle_at]
  exact CornerCrossings.vertical_projectedSides_reverse original (originalRow rowSkip row) column adjacent depth

/-- Check coverage of the exact target using all original projected source triangles. -/
public def inspectCover (saved : ProjectedFanBank original depth rowSkip) (target : Box) :
    RectangleCover.Scans saved.triangle target :=
  RectangleCover.inspect saved.triangle target

end ProjectedFanBank

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation
