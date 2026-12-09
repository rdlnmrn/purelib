module

import Purelib.Curves.Superelliptic.Branches.Grid.BranchPathVertical.Start

public import Purelib.Curves.Superelliptic.Branches.Grid.BranchPathVertical.Prefixes
import Purelib.Curves.Superelliptic.Branches.Grid.BranchPathVertical.Joins
public import Purelib.Curves.Superelliptic.Branches.Attachment.NativeRightCell
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Vector.Dependent

/-! # Native paths of the complete original ascending branch column -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.Grid (ClearGrid)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints pathEndpoints_ofFn)
open Framed (ChartDomains RightColumnPrefixes rightColumnMatching)

namespace Framed

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}

/-- The actual retained ascending branch column is nonempty. -/
public theorem verticalSideColumn_positive (framed : Framed original) (branch : Fin curve.polynomial.natDegree)
    (path : framed.BranchFramePath branch) (path_eq : path = framed.prepareBranchFramePath branch) (depth : Nat) :
    0 < (framed.prepareVerticalSideColumn branch path path_eq depth).val.length := by
  obtain ⟨first, tail, shape, _⟩ := framed.prepareVerticalSideColumn_start branch path path_eq depth
  exact Eq.mpr (congrArg (fun cells => 0 < cells.length) shape) (Nat.zero_lt_succ tail.length)

end Framed

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

/-- Concatenate the displayed local paths along their actual neighboring endpoints. -/
private theorem joinWords {count vertexCount : Nat} (positive : 0 < count)
    (first last : Fin count → Fin vertexCount) (read : Fin count → List (OrientedEdge vertexCount))
    (paths : ∀ index, PathEndpoints OrientedEdge.start OrientedEdge.finish (read index) (first index) (last index))
    (adjacent : ∀ (index : Nat) (next : index + 1 < count),
      last ⟨index, Nat.lt_trans (Nat.lt_succ_self index) next⟩ = first ⟨index + 1, next⟩) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish (List.ofFn read).flatten
      (first ⟨0, positive⟩) (last ⟨count - 1, Nat.sub_lt positive Nat.zero_lt_one⟩) := by
  cases count with
  | zero => exact (Nat.lt_irrefl _ positive).elim
  | succ count =>
    have coarse := pathEndpoints_ofFn first last (fun index : Fin (count + 1) => index)
      (fun index => adjacent index.val (Nat.succ_lt_succ index.isLt))
    have whole := coarse.flatMap id read paths
    have shape : (List.ofFn (fun index : Fin (count + 1) => index)).flatMap read = (List.ofFn read).flatten :=
      (Flatten.flatMap_eq _ _).trans (congrArg List.flatten OfFn.Basic.map_ofFn)
    exact shape ▸ whole

/-- Concatenate each actual stored row's word by traversing the same dependent spine once. -/
private def concatenateRows {Edge : Type} : {count : Nat} → {family : Fin count → Type 1} →
    (entries : DependentVector family) → (∀ index, family index → List Edge) → List Edge
  | _, _, .nil, _ => []
  | _, _, .cons head tail, read => read 0 head ++ concatenateRows tail (fun index => read index.succ)

/-- A structural read of the stored rows gives the identical original indexed concatenation. -/
private theorem concatenateRows_eq {Edge : Type} : {count : Nat} → {family : Fin count → Type 1} →
    (entries : DependentVector family) → (read : ∀ index, family index → List Edge) →
    concatenateRows entries read = (List.ofFn fun index => read index (entries.get index)).flatten
  | _, _, .nil, _ => rfl
  | _, _, .cons head tail, read => by
    rewrite [OfFn.Basic.ofFn_succ, List.flatten_cons]
    exact congrArg (read 0 head ++ ·) (concatenateRows_eq tail (fun index => read index.succ))

namespace NativeVerticalColumn

set_option cleanup.letToHave false in
/-- The retained original cells of the vertical column at the common refinement depth. -/
@[expose] public def SourceData
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {saved : realized.Collars start requested} (fine : saved.Refinement)
    (branch : Fin curve.polynomial.natDegree) (path : domains.val.BranchFramePath branch)
    (path_eq : path = domains.val.prepareBranchFramePath branch) : Type :=
  let column := domains.val.prepareVerticalSideColumn branch path path_eq (prepared.cells.depth + fine.1)
  {source : List (ClearGrid.Cell curve.polynomial domains.val.bank.ambient) // source = column.val}

set_option cleanup.letToHave false in
/-- The original strict-prefix table used to pay every retained row of the vertical column. -/
@[expose] public def Prefixes
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {saved : realized.Collars start requested} (fine : saved.Refinement)
    (branch : Fin curve.polynomial.natDegree) (path : domains.val.BranchFramePath branch)
    (path_eq : path = domains.val.prepareBranchFramePath branch) : Type :=
  let column := domains.val.prepareVerticalSideColumn branch path path_eq (prepared.cells.depth + fine.1)
  RightColumnPrefixes prepared.edges column.val column.property.1

set_option cleanup.letToHave false in
/-- The prepared ordinary or cap coface rows of the vertical column in original bounded order. -/
@[expose] public def Rows (caps : Caps saved fine fineRealized)
    (branch : Fin curve.polynomial.natDegree) (path : domains.val.BranchFramePath branch)
    (path_eq : path = domains.val.prepareBranchFramePath branch) (initial : Fin sheets)
    (prefixes : Prefixes prepared fine branch path path_eq) : Type 2 :=
  let column := domains.val.prepareVerticalSideColumn branch path path_eq (prepared.cells.depth + fine.1)
  DependentVector (fun index : Fin column.val.length =>
    NativeRightRow caps (column.property.1 (column.val[index.val]'index.isLt) (List.getElem_mem index.isLt))
      (prefixes.paid initial index))

set_option cleanup.letToHave false in
/-- The concatenated directed word and endpoint certificate in the combined vertex bank. -/
@[expose] public def WordData (caps : Caps saved fine fineRealized)
    (branch : Fin curve.polynomial.natDegree) (path : domains.val.BranchFramePath branch)
    (path_eq : path = domains.val.prepareBranchFramePath branch) (initial : Fin sheets)
    (prefixes : Prefixes prepared fine branch path path_eq)
    (rows : Rows caps branch path path_eq initial prefixes) : Type :=
  let depth := prepared.cells.depth + fine.1
  let column := domains.val.prepareVerticalSideColumn branch path path_eq depth
  let cells := column.val
  let positive := domains.val.verticalSideColumn_positive branch path path_eq depth
  let low : Fin cells.length := ⟨0, positive⟩
  let high : Fin cells.length := ⟨cells.length - 1, Nat.sub_lt positive Nat.zero_lt_one⟩
  let arrived := (prepared.edges.along path.2).forward initial
  {word : List (OrientedEdge (fineRealized.vertices.count + caps.counts.total)) //
    word = (List.ofFn fun index : Fin cells.length => (rows.get index).2.2.val).flatten ∧
    PathEndpoints OrientedEdge.start OrientedEdge.finish word
      ((rows.get low).vertex false initial) ((rows.get high).vertex true arrived)}

end NativeVerticalColumn

section NativeVerticalColumnMetadata

attribute [local irreducible] LiftedMeshes.VertexPreparation LiftedMeshes.VertexPreparation.Collars
  PuncturedFaces.CellMeshes.Refinement LiftedMeshes.VertexPreparation.Collars.Caps
  Framed.BranchFramePath NativeVerticalColumn.SourceData NativeVerticalColumn.Prefixes
  NativeVerticalColumn.Rows NativeVerticalColumn.WordData

set_option genInjectivity false in
set_option cleanup.letToHave false in
/-- The actual original column rows and strict-prefix table with their concatenated native edge path.

Each bounded row retains the same located grid cell, actual lifted cofaces,
and mapped word. The full word follows the original row order and connects
its same first and final mapped corners at their actual incoming and arrived sheets.
-/
public structure NativeVerticalColumn (caps : Caps saved fine fineRealized)
    (branch : Fin curve.polynomial.natDegree) (path : domains.val.BranchFramePath branch)
    (path_eq : path = domains.val.prepareBranchFramePath branch) (initial : Fin sheets) : Type 2 where
  /-- The same retained original cells of the vertical column. -/
  sourceData : NativeVerticalColumn.SourceData prepared fine branch path path_eq
  /-- The original strict-prefix table used to pay every one of the retained rows. -/
  prefixes : NativeVerticalColumn.Prefixes prepared fine branch path path_eq
  /-- The same prepared ordinary or cap coface rows in their original bounded order. -/
  rows : NativeVerticalColumn.Rows caps branch path path_eq initial prefixes
  /-- The same concatenated directed word and its endpoint certificate in the combined vertex bank. -/
  wordData : NativeVerticalColumn.WordData caps branch path path_eq initial prefixes rows

end NativeVerticalColumnMetadata

namespace NativeVerticalColumn

variable {caps : Caps saved fine fineRealized} {branch : Fin curve.polynomial.natDegree}
  {path : domains.val.BranchFramePath branch} {path_eq : path = domains.val.prepareBranchFramePath branch}
  {initial : Fin sheets}

/-- Read the same retained original cells of the vertical column. -/
@[expose] public def source (native : NativeVerticalColumn caps branch path path_eq initial) :
    List (ClearGrid.Cell curve.polynomial domains.val.bank.ambient) :=
  native.sourceData.val

/-- Read the same concatenated directed word in the combined ordinary and cap vertex bank. -/
@[expose] public def edges (native : NativeVerticalColumn caps branch path path_eq initial) :
    List (OrientedEdge (fineRealized.vertices.count + caps.counts.total)) :=
  native.wordData.val

set_option cleanup.letToHave false in
/-- The retained native word starts at the original incoming sheet and reaches the original branch-walk arrival. -/
public theorem endpoints (native : NativeVerticalColumn caps branch path path_eq initial) :
    let depth := prepared.cells.depth + fine.1
    let column := domains.val.prepareVerticalSideColumn branch path path_eq depth
    let positive := domains.val.verticalSideColumn_positive branch path path_eq depth
    let low : Fin column.val.length := ⟨0, positive⟩
    let high : Fin column.val.length := ⟨column.val.length - 1, Nat.sub_lt positive Nat.zero_lt_one⟩
    PathEndpoints OrientedEdge.start OrientedEdge.finish native.edges
      ((native.rows.get low).vertex false initial)
      ((native.rows.get high).vertex true ((prepared.edges.along path.2).forward initial)) :=
  native.wordData.property.2

end NativeVerticalColumn

set_option cleanup.letToHave false in
/-- Prepare each original vertical coface row at its saved incoming sheet and concatenate the original native words. -/
public def prepareNativeVerticalColumn (fineRealized : prepared.VertexPreparation
    ⟨prepared.cells.depth + fine.1, fine.2.val⟩) (caps : Caps saved fine fineRealized)
    (branch : Fin curve.polynomial.natDegree) (path : domains.val.BranchFramePath branch)
    (path_eq : path = domains.val.prepareBranchFramePath branch) (initial : Fin sheets) :
    NativeVerticalColumn caps branch path path_eq initial := by
  let depth := prepared.cells.depth + fine.1
  let column := domains.val.prepareVerticalSideColumn branch path path_eq depth
  let cells := column.val
  let positive := domains.val.verticalSideColumn_positive branch path path_eq depth
  let prefixes := RightColumnPrefixes.prepare prepared.edges cells column.property.1
  let member (index : Fin cells.length) := column.property.1 (cells[index.val]'index.isLt) (List.getElem_mem index.isLt)
  let seed := fun index => prefixes.paid initial index
  let arrive := fun index : Fin cells.length =>
    (prepared.edges.sideMatching (cells[index.val]'index.isLt) (member index) .right).forward (seed index)
  let rows := DependentVector.ofFn fun index : Fin cells.length =>
    prepareNativeRightRow fineRealized caps (member index) (seed index)
  let first := fun index : Fin cells.length => (rows.get index).vertex false (seed index)
  let last := fun index : Fin cells.length => (rows.get index).vertex true (arrive index)
  let read := fun index : Fin cells.length => (rows.get index).2.2.val
  have paths (index : Fin cells.length) : PathEndpoints OrientedEdge.start OrientedEdge.finish
      (read index) (first index) (last index) := (rows.get index).endpoints
  have adjacent (index : Nat) (next : index + 1 < cells.length) :
      last ⟨index, Nat.lt_trans (Nat.lt_succ_self index) next⟩ = first ⟨index + 1, next⟩ := by
    let before : Fin cells.length := ⟨index, Nat.lt_trans (Nat.lt_succ_self index) next⟩
    let after : Fin cells.length := ⟨index + 1, next⟩
    let traversed := cells.take (index + 1)
    let paid := (rightColumnMatching prepared.edges traversed
      (fun row included => column.property.1 row (List.mem_of_mem_take included))).forward initial
    have previous := (congrArg ((rows.get before).vertex true) (prefixes.paid_through initial before)).trans
      ((rows.get before).vertex_of_location true paid)
    have following := (congrArg ((rows.get after).vertex false) (prefixes.paid_eq initial after)).trans
      ((rows.get after).vertex_of_location false paid)
    have original := domains.val.verticalColumn_cornerJoin fineRealized.identified saved.1
      branch path path_eq initial index next
    exact previous.trans ((congrArg (Fin.castAdd caps.counts.total) original).trans following.symm)
  let word := concatenateRows rows (fun _ row => row.2.2.val)
  have wordEq : word = (List.ofFn read).flatten := concatenateRows_eq rows (fun _ row => row.2.2.val)
  have joined := joinWords positive first last read paths adjacent
  let low : Fin cells.length := ⟨0, positive⟩
  let high : Fin cells.length := ⟨cells.length - 1, Nat.sub_lt positive Nat.zero_lt_one⟩
  have incoming := congrArg ((rows.get low).vertex false) (prefixes.paid_first initial positive)
  have reached := (prefixes.paid_final initial positive).trans
    (domains.val.prepareVerticalSideColumn_along branch path path_eq depth prepared.edges initial)
  have outgoing := congrArg ((rows.get high).vertex true) reached
  exact ⟨⟨cells, rfl⟩, prefixes, rows, ⟨word, wordEq, wordEq.symm ▸ (joined.castStart incoming).castFinish outgoing⟩⟩

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
