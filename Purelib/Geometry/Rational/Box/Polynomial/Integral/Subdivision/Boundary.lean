module

public import Purelib.Geometry.Rational.Box.Polynomial.Integral.Subdivision
public import Purelib.Geometry.Rational.Box.Polynomial.Green.Subdivision.Programs
public import Purelib.Approximation.Gaussian.Arithmetic.Add
public import Purelib.Topology.Chain.PathBoundary
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Rational.Box.Subdivision.Sewing
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map

/-! # Ordered original boundary programs of a finite coordinate-cut tree -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates.CutTree

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Arithmetic.Add (coherentAdd_zero_right)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.List.Map (map_id)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Geometry.Rational.Box.Gaussian.Corners (sideStart sideFinish)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Polynomial.Multivariate (Sparse)

/-- Read the actual ordered descendant sides of an original side in a finite cut tree.

Each recorded cut expands the original side using its stored child-side
order. Each terminal occurrence retains its own native box and side index.
-/
@[expose] public def exteriorPieces {source : Canonical → Rational} {box : Box} {parent : CachedProgram}
    (tree : CutTree source box parent) (side : Fin 4) : List (Box × Fin 4) :=
  match tree with
  | .leaf _ => [(box, side)]
  | .split detail first last =>
    (detail.cut.exterior side).flatMap fun piece =>
      Fin.cases (first.exteriorPieces piece.2)
        (Fin.cases (last.exteriorPieces piece.2) Fin.elim0) piece.1

/-- Replacing each genuine path edge by its actual endpoint path preserves both endpoints. -/
private theorem pieces_path {Vertex Item Piece : Type}
    {first last : Item → Vertex} {start finish : Vertex} {items : List Item}
    (path : PathEndpoints first last items start finish)
    (pieces : Item → List Piece) {pieceFirst pieceLast : Piece → Vertex}
    (expand : ∀ item, PathEndpoints pieceFirst pieceLast (pieces item) (first item) (last item)) :
    PathEndpoints pieceFirst pieceLast (items.flatMap pieces) start finish := by
  induction path with
  | nil vertex => exact .nil vertex
  | @cons item remaining finish tail continued =>
    rw [Flatten.flatMap_cons]
    exact (expand item).append continued

/-- The ordered actual descendant sides keep the exact original side endpoints and every joined vertex. -/
public theorem exteriorPieces_path {source : Canonical → Rational} {box : Box} {parent : CachedProgram}
    (tree : CutTree source box parent) (side : Fin 4) :
    PathEndpoints (fun piece => sideStart piece.1 piece.2) (fun piece => sideFinish piece.1 piece.2)
      (tree.exteriorPieces side) (sideStart box side) (sideFinish box side) := by
  induction tree generalizing side with
  | leaf program => exact .cons (.nil _)
  | split detail first last left right =>
    rw [exteriorPieces]
    apply pieces_path (detail.cut.exterior_path side)
    intro piece
    let goal := fun index =>
      PathEndpoints (fun leaf => sideStart leaf.1 leaf.2) (fun leaf => sideFinish leaf.1 leaf.2)
        (Fin.cases (first.exteriorPieces piece.2) (Fin.cases (last.exteriorPieces piece.2) Fin.elim0) index)
        (sideStart (detail.cut.child index) piece.2) (sideFinish (detail.cut.child index) piece.2)
    exact Fin.cases (motive := goal) (left piece.2)
      (Fin.cases (motive := fun index => goal index.succ) (right piece.2)
          (fun impossible => nomatch impossible)) piece.1

/-- An original chart sends the retained directed side path to the same physical endpoints.

Only the actual native vertices are mapped. The descendant side list and
its incidence order stay the same under the physical chart.
-/
public theorem exteriorPieces_image_path {source : Canonical → Rational} {box : Box} {parent : CachedProgram}
    (tree : CutTree source box parent) (side : Fin 4) {Physical : Type} (image : Canonical → Physical) :
    PathEndpoints (fun piece => image (sideStart piece.1 piece.2))
      (fun piece => image (sideFinish piece.1 piece.2))
      (tree.exteriorPieces side) (image (sideStart box side)) (image (sideFinish box side)) := by
  have mapped {pieces : List (Box × Fin 4)} {start finish : Canonical}
      (path : PathEndpoints (fun piece => sideStart piece.1 piece.2)
        (fun piece => sideFinish piece.1 piece.2) pieces start finish) :
      PathEndpoints (fun piece => image (sideStart piece.1 piece.2))
        (fun piece => image (sideFinish piece.1 piece.2)) pieces (image start) (image finish) := by
    induction path with
    | nil vertex => exact .nil _
    | cons tail continued => exact .cons continued
  exact mapped (tree.exteriorPieces_path side)

/-- The ordered exact programs on one original side and their comparison to the original full side.

The leaf list consists of the actual descendant side programs in the
original directed traversal order. The comparison keeps the same
original polynomial-boundary source at the root.
-/
public abbrev SidePrograms {box : Box} {horizontal vertical : Sparse Rational 2}
    (boundary : PolynomialBoundary box horizontal vertical) (side : Fin 4) :=
  (word : List RefinementProgram) ×
    NamedEquivalent (boundary.sideProgram side).output.name (RefinementProgram.outputSum word).name

/-- Query an original side of the cut tree and compare its exact program with the ordered exact leaf word.

Each internal node replaces the queried original side by its real
exterior child pieces from the recorded cut. The recursive comparisons
come from the same two child trees and the same original polynomial
component tables. The finite output fold retains each original occurrence
in the directed order, including top and left sides.
-/
@[expose] public def sidePrograms {source : Canonical → Rational} {box : Box} {parent : CachedProgram}
    {horizontal vertical : Sparse Rational 2} (tree : CutTree source box parent)
    (boundaries : (nativeBox : Box) → PolynomialBoundary nativeBox horizontal vertical)
    (side : Fin 4) : SidePrograms (boundaries box) side :=
  match tree with
  | .leaf _ =>
    let program := (boundaries box).sideProgram side
    ⟨[program], (coherentAdd_zero_right program.output).symm⟩
  | .split detail firstTree lastTree =>
    let first := firstTree.sidePrograms boundaries
    let last := lastTree.sidePrograms boundaries
    let children := fun index => boundaries (detail.cut.child index)
    let sideSource := fun piece : Fin 2 × Fin 4 => (children piece.1).sideProgram piece.2
    let result := fun piece : Fin 2 × Fin 4 =>
      Fin.cases (motive := fun index => SidePrograms (children index) piece.2)
        (first piece.2) (Fin.cases (motive := fun index : Fin 1 => SidePrograms (children index.succ) piece.2)
          (last piece.2) (fun impossible => nomatch impossible)) piece.1
    let rows := fun piece => (result piece).1
    let pieces := detail.cut.exterior side
    let leaves := pieces.flatMap rows
    let rowOutput := fun piece => RefinementProgram.outputSum (rows piece)
    let sourceOutput := RefinementProgram.outputSum (pieces.map sideSource)
    let output := RefinementProgram.outputSum leaves
    let compare := RefinementProgram.outputSum_flatMap_compare_ofObservations sideSource rows id
      (fun piece => (sideSource piece).output) (fun program => program.output) (fun _ => rfl) (fun _ => rfl)
      rowOutput (fun piece => congrArg RefinementProgram.outputSum (map_id (rows piece)).symm)
      (fun piece => (result piece).2) pieces sourceOutput output rfl
      (congrArg RefinementProgram.outputSum (map_id leaves).symm)
    have sourceEq : compare.first = sourceOutput := compare.source_eq
    have target : compare.last = output :=
      compare.target_eq.trans (congrArg RefinementProgram.outputSum (map_id leaves))
    have refined : NamedEquivalent sourceOutput.name output.name := by
      rw [← sourceEq, ← target]
      exact compare.equivalent
    let rootSide := (boundaries box).sideProgram side
    let cutSide := PolynomialBoundary.cut_exterior_output detail.cut (boundaries box) children side
    ⟨leaves, (coherentAdd_zero_right rootSide.output).symm.trans (cutSide.trans refined)⟩

/-- Mapping retained child entries distributes over their ordered physical expansion. -/
private theorem map_pieces {Item Piece Reading : Type} (read : Piece → Reading) (pieces : Item → List Piece)
    (items : List Item) :
    (items.flatMap pieces).map read = items.flatMap (fun item => (pieces item).map read) := by
  induction items with
  | nil => rfl
  | cons item remaining ih =>
    rw [Flatten.flatMap_cons, Flatten.flatMap_cons, Map.map_append, ih]

/-- The retained side programs are exactly the programs of the actual directed descendant sides.

The same box and side coordinates determine the geometry and the cached
program at every occurrence, including repeated actual endpoint labels.
-/
public theorem sidePrograms_exteriorPieces {source : Canonical → Rational} {box : Box} {parent : CachedProgram}
    {horizontal vertical : Sparse Rational 2} (tree : CutTree source box parent)
    (boundaries : (nativeBox : Box) → PolynomialBoundary nativeBox horizontal vertical)
    (side : Fin 4) :
    (tree.sidePrograms boundaries side).1 =
      (tree.exteriorPieces side).map (fun piece => (boundaries piece.1).sideProgram piece.2) := by
  induction tree generalizing side with
  | leaf program => rfl
  | split detail first last left right =>
    let result := fun piece : Fin 2 × Fin 4 =>
      Fin.cases (motive := fun index => SidePrograms (boundaries (detail.cut.child index)) piece.2)
        (first.sidePrograms boundaries piece.2)
        (Fin.cases (motive := fun index : Fin 1 => SidePrograms (boundaries (detail.cut.child index.succ)) piece.2)
          (last.sidePrograms boundaries piece.2) (fun impossible => nomatch impossible)) piece.1
    let boxes : Fin 2 × Fin 4 → List (Box × Fin 4) := fun piece =>
      Fin.cases (first.exteriorPieces piece.2) (Fin.cases (last.exteriorPieces piece.2) Fin.elim0) piece.1
    let read := fun piece : Box × Fin 4 => (boundaries piece.1).sideProgram piece.2
    have readback (piece : Fin 2 × Fin 4) : (result piece).1 = (boxes piece).map read := by
      let goal := fun index => (result (index, piece.2)).1 = (boxes (index, piece.2)).map read
      exact Fin.cases (motive := goal) (left piece.2)
        (Fin.cases (motive := fun index => goal index.succ) (right piece.2)
          (fun impossible => nomatch impossible)) piece.1
    calc
      _ = (detail.cut.exterior side).flatMap (fun piece => (result piece).1) := rfl
      _ = (detail.cut.exterior side).flatMap (fun piece => (boxes piece).map read) :=
        Flatten.flatMap_congr_direct _ _ _ (fun piece _ => readback piece)
      _ = _ := (map_pieces read boxes (detail.cut.exterior side)).symm

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates.CutTree
