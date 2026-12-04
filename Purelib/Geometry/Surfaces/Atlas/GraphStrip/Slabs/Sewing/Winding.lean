module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Edge
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Region
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Winding
-- Read the original bank-ordered body of the region owner's cell word.
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Append
import Purelib.Data.List.Permutation
import Purelib.Tactic.QuotientFreeOmega

/-! # Exact winding of a sewn graph-strip boundary -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Data renaming Vector → VectorData
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Topology.Surface.Triangulation

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {parameter : Rational}
  (layout : Sewing strips cuts points)

/-- The same cell's four directed sides and both directed diagonals, each at its original global occurrence. -/
@[expose] public def cellCorners (cell : layout.CellOccurrence) : List (Corner layout.triangulation) :=
  (List.ofFn (layout.cellSide cell.1 cell.2)) ++
    [layout.cellDiagonal cell.1 cell.2 false, layout.cellDiagonal cell.1 cell.2 true]

/-- Read the actual three corner positions of an original bank face. -/
private def faceCorners (face : FaceOccurrence layout.banks) : List (Corner layout.triangulation) :=
  List.ofFn (layout.corner face)

/-- The checked face table reads the original bank faces in their retained order. -/
private theorem faceBlocks_eq :
    Corner.faceBlocks layout.triangulation = layout.occurrences.flatMap (faceCorners layout) := by
  let read := faceCorners layout
  have materialized := congrArg (fun word => word.flatMap read) (OfFn.Basic.ofFn_getElem layout.occurrences)
  change (List.ofFn (fun index : Fin layout.occurrences.length => layout.source index)).flatMap read =
    layout.occurrences.flatMap read at materialized
  refine Eq.trans ?_ materialized
  change (List.ofFn (fun face : Fin layout.occurrences.length => face)).flatMap
    (Corner.faceEnumeration layout.triangulation) = _
  have sources : List.ofFn (fun index : Fin layout.occurrences.length => layout.source index) =
      (List.ofFn (fun index : Fin layout.occurrences.length => index)).map layout.source :=
    (OfFn.Basic.map_ofFn (function := fun index : Fin layout.occurrences.length => index)).symm
  rw [sources, Flatten.flatMap_map]
  apply Flatten.flatMap_congr_direct
  intro face _
  apply OfFn.Basic.ofFn_congr
  intro position
  rw [layout.corner_eq, layout.faceIndex_source]

/-- One cell's corner row is a permutation of the original six corner occurrences of its two triangles. -/
private theorem cellCorners_perm (bank : Fin bankCount) (cell : (layout.banks bank).Cell) :
    List.Perm (faceCorners layout ⟨bank, cell.castAdd _⟩ ++ faceCorners layout ⟨bank, cell.natAdd _⟩)
      (layout.cellCorners ⟨bank, cell⟩) := by
  change List.Perm _ (List.ofFn (layout.cellSide bank cell) ++ _)
  rw [layout.cellSides_eq, layout.cellDiagonal_false, layout.cellDiagonal_true]
  let first : FaceOccurrence layout.banks := ⟨bank, cell.castAdd _⟩
  let last : FaceOccurrence layout.banks := ⟨bank, cell.natAdd _⟩
  let a := layout.corner first 0
  let b := layout.corner first 1
  let c := layout.corner first 2
  let d := layout.corner last 0
  let e := layout.corner last 1
  let f := layout.corner last 2
  change List.Perm [a, b, c, d, e, f] [a, b, e, f, c, d]
  exact .cons a (.cons b (Permutation.append_swap [c, d] [e, f] []))

/-- Grouping original faces by each cell keeps the exact original corner occurrences. -/
private theorem bank_corners_perm (bank : Fin bankCount) :
    List.Perm ((List.ofFn fun face : (layout.banks bank).Face => ⟨bank, face⟩).flatMap (faceCorners layout))
      ((layout.banks bank).word.flatMap fun cell => layout.cellCorners ⟨bank, cell⟩) := by
  let first (cell : (layout.banks bank).Cell) : FaceOccurrence layout.banks := ⟨bank, cell.castAdd _⟩
  let last (cell : (layout.banks bank).Cell) : FaceOccurrence layout.banks := ⟨bank, cell.natAdd _⟩
  let row := faceCorners layout
  let cells := (layout.banks bank).word
  have halves : (List.ofFn fun face : (layout.banks bank).Face => ⟨bank, face⟩) =
      cells.map first ++ cells.map last := by
    rw [OfFn.Basic.ofFn_add]
    change _ = (List.ofFn id).map first ++ (List.ofFn id).map last
    rw [OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn]
    rfl
  rw [halves]
  have interleaved := Permutation.flatMap row (Permutation.interleave_maps first last cells)
  rw [Flatten.flatMap_assoc_direct] at interleaved
  refine interleaved.trans ?_
  have retain (word : List (layout.banks bank).Cell) :
      List.Perm (word.flatMap fun cell => [first cell, last cell].flatMap row)
        (word.flatMap fun cell => layout.cellCorners ⟨bank, cell⟩) := by
    induction word with
    | nil => exact .nil
    | cons cell tail kept =>
        exact (Permutation.append_right _ (cellCorners_perm layout bank cell)).trans
          (Permutation.append_left (layout.cellCorners ⟨bank, cell⟩) kept)
  exact retain cells

/-- The checked original corners permute to the actual cell-side and diagonal occurrence rows. -/
public theorem corner_blocks_permutation :
    List.Perm (Corner.faceBlocks layout.triangulation) (layout.cellWord.flatMap layout.cellCorners) := by
  let corners := faceCorners layout
  have bankWords := congrArg (fun word => word.flatMap corners)
    (layout.occurrences_eq.trans (faceOccurrences_eq_banks layout.banks))
  have faceWords := (faceBlocks_eq layout).trans bankWords
  rw [faceWords, Flatten.flatMap_assoc_direct]
  change List.Perm _ (((List.ofFn fun bank : Fin bankCount => bank).flatMap fun bank =>
    (layout.banks bank).word.map (fun cell => (⟨bank, cell⟩ : layout.CellOccurrence))).flatMap layout.cellCorners)
  rw [Flatten.flatMap_assoc_direct]
  have enroll (banks : List (Fin bankCount)) :
      List.Perm
        (banks.flatMap fun bank =>
          (List.ofFn fun face : (layout.banks bank).Face => ⟨bank, face⟩).flatMap (faceCorners layout))
        (banks.flatMap fun bank =>
          ((layout.banks bank).word.map (fun cell => (⟨bank, cell⟩ : layout.CellOccurrence))).flatMap
            layout.cellCorners) := by
    induction banks with
    | nil => exact .nil
    | cons bank tail kept =>
        have original := bank_corners_perm layout bank
        have materialized := Flatten.flatMap_map layout.cellCorners
          (fun cell => (⟨bank, cell⟩ : layout.CellOccurrence)) (layout.banks bank).word
        have retained : List.Perm _ (((layout.banks bank).word.map
          (fun cell => (⟨bank, cell⟩ : layout.CellOccurrence))).flatMap layout.cellCorners) :=
          materialized.symm ▸ original
        exact (Permutation.append_right _ retained).trans (Permutation.append_left _ kept)
  exact enroll _

/-- Every actual slab cell contributes exactly two original triangulation faces. -/
public theorem face_count_eq_cell_count :
    layout.occurrences.length = layout.cellWord.length + layout.cellWord.length := by
  rw [layout.occurrences_eq, faceOccurrences_eq_banks]
  change ((List.ofFn fun bank : Fin bankCount => bank).flatMap _).length =
    ((List.ofFn fun bank : Fin bankCount => bank).flatMap _).length +
      ((List.ofFn fun bank : Fin bankCount => bank).flatMap _).length
  have count (banks : List (Fin bankCount)) :
      (banks.flatMap fun bank => List.ofFn fun face : (layout.banks bank).Face => (⟨bank, face⟩ :
        FaceOccurrence layout.banks)).length =
      (banks.flatMap fun bank => (layout.banks bank).word.map fun cell => (⟨bank, cell⟩ :
        layout.CellOccurrence)).length +
      (banks.flatMap fun bank => (layout.banks bank).word.map fun cell => (⟨bank, cell⟩ :
        layout.CellOccurrence)).length := by
    induction banks with
    | nil => rfl
    | cons bank tail kept =>
      simp only [Flatten.flatMap_cons, Append.length_append, OfFn.Basic.length_ofFn, Map.length_map]
      have cells : (layout.banks bank).word.length = (layout.banks bank).intervals.length := OfFn.Basic.length_ofFn
      rw [cells, kept]
      change (layout.banks bank).intervals.length + (layout.banks bank).intervals.length + _ = _
      omega0
  exact count _

variable {layout}
  {gluing : Gluing layout.triangulation} {orders : VectorData (LinkOrder layout.triangulation) vertexCount}

/-- The original cell side folds give the exterior smooth turn and the same triangulation's face excess.

The four actual sides of each original cell are compared to its sector
opening minus one full turn. Both occurrences of each generated diagonal
cancel, and the original checked incidence cancels the physical seams.
This keeps the cell-level whole turn separate from the triangulation.
-/
public theorem boundary_sides_eq_cell_excess (positive : 0 < parameter) (surface : Manifold gluing orders)
    (sector side : Corner layout.triangulation → Lifted parameter)
    (opposite : ∀ pair ∈ surface.incidence.internalCornerPairs,
      Lifted.compose (side pair.1) (side pair.2) = Lifted.zero positive)
    (diagonals : ∀ cell : layout.CellOccurrence,
      Lifted.compose (side (layout.cellDiagonal cell.1 cell.2 false)) (side (layout.cellDiagonal cell.1 cell.2 true)) =
        Lifted.zero positive)
    (cells : ∀ cell : layout.CellOccurrence,
      Lifted.sum positive side (List.ofFn (layout.cellSide cell.1 cell.2)) =
        Lifted.compose (Lifted.sum positive sector (layout.cellCorners cell)) (Lifted.fullTurn positive).inverse) :
    Lifted.sum positive side surface.incidence.boundaryCorners =
      Lifted.sum positive (fun face => Lifted.compose
        (Lifted.sum positive sector (Corner.faceEnumeration layout.triangulation face))
        (Lifted.halfTurn positive).inverse) (List.ofFn (fun face : Fin layout.occurrences.length => face)) := by
  let half := Lifted.halfTurn positive
  let full := Lifted.fullTurn positive
  let faces := List.ofFn fun face : Fin layout.occurrences.length => face
  let sectorSum := Lifted.sum positive sector (Corner.faceBlocks layout.triangulation)
  have sewn := Lifted.sum_sewn_eq positive side (Corner.faceBlocks layout.triangulation)
    surface.incidence.boundaryCorners surface.incidence.internalCornerPairs
    surface.incidence.corner_occurrence_permutation opposite
  have cellSide (cell : layout.CellOccurrence) :
      Lifted.sum positive side (layout.cellCorners cell) =
        Lifted.sum positive side (List.ofFn (layout.cellSide cell.1 cell.2)) := by
    change Lifted.sum positive side (List.ofFn (layout.cellSide cell.1 cell.2) ++
      [layout.cellDiagonal cell.1 cell.2 false, layout.cellDiagonal cell.1 cell.2 true]) = _
    rw [Lifted.sum_append]
    have diagonal := congrArg (Lifted.compose (side (layout.cellDiagonal cell.1 cell.2 false)))
      (Lifted.sum_singleton positive side (layout.cellDiagonal cell.1 cell.2 true))
    rw [diagonals] at diagonal
    change Lifted.compose _ (Lifted.compose
      (side (layout.cellDiagonal cell.1 cell.2 false))
      (Lifted.sum positive side [layout.cellDiagonal cell.1 cell.2 true])) = _
    rw [diagonal, Lifted.compose_zero]
  have counts : Lifted.naturalMultiple half faces.length = Lifted.naturalMultiple full layout.cellWord.length := by
    have faceLength : faces.length = layout.occurrences.length := OfFn.Basic.length_ofFn
    rw [faceLength, layout.face_count_eq_cell_count, Lifted.naturalMultiple_add]
    exact (Lifted.naturalMultiple_compose half half layout.cellWord.length).symm.trans
      (congrArg (fun turn => Lifted.naturalMultiple turn layout.cellWord.length) (Lifted.halfTurn_compose positive))
  have byCells : Lifted.sum positive (fun cell : layout.CellOccurrence =>
      Lifted.compose (Lifted.sum positive sector (layout.cellCorners cell)) full.inverse) layout.cellWord =
        Lifted.compose sectorSum (Lifted.naturalMultiple full layout.cellWord.length).inverse := by
    rw [Lifted.sum_compose, ← Lifted.sum_flatMap, ← Lifted.inverse_sum, Lifted.sum_constant]
    exact congrArg (fun turn => Lifted.compose turn (Lifted.naturalMultiple full layout.cellWord.length).inverse)
      (Lifted.sum_permutation positive sector layout.corner_blocks_permutation).symm
  have byFaces : Lifted.sum positive (fun face => Lifted.compose
        (Lifted.sum positive sector (Corner.faceEnumeration layout.triangulation face)) half.inverse) faces =
        Lifted.compose sectorSum (Lifted.naturalMultiple full layout.cellWord.length).inverse := by
    rw [Lifted.sum_compose, ← Lifted.sum_flatMap, ← Lifted.inverse_sum, Lifted.sum_constant, counts]
    rfl
  have orig := sewn.symm.trans (Lifted.sum_permutation positive side layout.corner_blocks_permutation)
  have grouped := Lifted.sum_flatMap positive side layout.cellCorners layout.cellWord
  have paid := Lifted.sum_congr positive layout.cellWord
    (fun cell => Lifted.sum positive side (layout.cellCorners cell))
    (fun cell => Lifted.compose (Lifted.sum positive sector (layout.cellCorners cell)) full.inverse)
    (fun cell _ => (cellSide cell).trans (cells cell))
  exact orig.trans (grouped.trans (paid.trans (byCells.trans byFaces.symm)))

/-- Original affine vertex turns and original cell side scans give the Euler winding of the actual exterior.

Each retained closed fan covers one turn. Each exterior scan reads the
signed complement of its same original reordered open fan. The original
cell scans account for the face excess via their four outer sides, so the
proof has no triangle-local winding or whole-exterior winding premise.
-/
public theorem boundary_winding_eq_euler_of_cells (positive : 0 < parameter) (surface : Manifold gluing orders)
    (boundary : BoundaryComponents surface) (sector side : Corner layout.triangulation → Lifted parameter)
    (exterior : Fin layout.triangulation.boundary.length → Lifted parameter)
    (closed : ∀ vertex ∈ surface.interiorVertices,
      Lifted.sum positive sector (orders vertex).corners = Lifted.fullTurn positive)
    (opened : ∀ cell, exterior cell = Lifted.compose (Lifted.halfTurn positive)
      (Lifted.sum positive sector (orders (surface.boundaryStart (surface.nextBoundary cell)).val).corners).inverse)
    (opposite : ∀ pair ∈ surface.incidence.internalCornerPairs,
      Lifted.compose (side pair.1) (side pair.2) = Lifted.zero positive)
    (diagonals : ∀ cell : layout.CellOccurrence,
      Lifted.compose (side (layout.cellDiagonal cell.1 cell.2 false)) (side (layout.cellDiagonal cell.1 cell.2 true)) =
        Lifted.zero positive)
    (cells : ∀ cell : layout.CellOccurrence,
      Lifted.sum positive side (List.ofFn (layout.cellSide cell.1 cell.2)) =
        Lifted.compose (Lifted.sum positive sector (layout.cellCorners cell)) (Lifted.fullTurn positive).inverse) :
    Lifted.compose
      (Lifted.sum positive exterior (boundary.decomposition.components.flatMap (fun component => component.nodes)))
      (Lifted.sum positive (fun cell => side (surface.incidence.boundaryCorner cell))
        (boundary.decomposition.components.flatMap (fun component => component.nodes))) =
      Lifted.integerTurns positive layout.triangulation.eulerCharacteristic :=
  boundary_winding_eq_euler positive surface (CornerEnumeration.ofManifold surface) boundary sector side exterior
    closed opened (boundary_sides_eq_cell_excess positive surface sector side opposite diagonals cells)

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
