module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.List.Membership
import Purelib.Data.List.Flatten
import Purelib.Data.List.Append
import Purelib.RootIsolation.SquareRoot.Grid.Walk
import Purelib.Data.Gaussian.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Polynomial.Geometry.Grid.FromStates

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits
import Purelib.Integration.Path.BoundaryRibbon
import Purelib.Integration.Path.IncrementArea
import Purelib.Polynomial.Geometry.Grid.CellBoundary
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Geometry.Grid.Extension
import Purelib.Polynomial.Geometry.Grid.RowCircuitOrder
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Riemann.Meshes.FramedPuncturedGrid
import Purelib.Riemann.Meshes.LiftedPuncturedGrid
import Purelib.Riemann.Meshes.PuncturedFaceLookup
import Purelib.Riemann.Meshes.PuncturedGridFaces
import Purelib.Riemann.Paths.OwnerLoopMonodromy
import Purelib.RootIsolation.SquareRoot.Grid.LiftedVertices
import Purelib.RootIsolation.SquareRoot.Grid.RootEdgeBank
import Purelib.RootIsolation.SquareRoot.Grid.RootFrames
import Purelib.RootIsolation.SquareRoot.Grid.Walk.ChainComparison
import Purelib.Topology.Mesh.RetracingWords
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.SewingRetraction
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.RegularArea
import Purelib.RootIsolation.SquareRoot.Grid.Inclusion.WindowOrder
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Data.List.Sublist
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.WindowCircuitOrder
import Purelib.Riemann.Meshes.GridLiftedFaces
import Purelib.Riemann.Meshes.PuncturedGridBoundary
import Purelib.Tactic.Ring
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.BranchProducts

public section

/-! The original ordered cell decomposition on the enlarged grid. Cached
regular occurrences retain their original locations, subdivided words and
actual arriving sheets; their polygon and connector areas are not erased. -/

section
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits.BranchCellBank.CircuitPartition

open Purelib
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits.BranchCellBank
open Purelib.Integration.Path
open Purelib.Polynomial.Geometry.Grid
open Purelib.Riemann.Meshes
open Purelib.RootIsolation.SquareRoot.Grid.EdgeBank
open Purelib.RootIsolation.SquareRoot.Grid.RootEdgeBank
open Purelib.RootIsolation.SquareRoot.Grid (RootEdgeBank)
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.RetracingWords
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing

open Purelib.Data.List

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Curves.Hyperelliptic.Branches.Cuts (Ambient)
open Purelib.Topology.Mesh.RetracingWords (AreaTerm wordArea wordArea_append)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Sewing.SewingRetraction (wordValue wordValue_append)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Riemann.Meshes.PuncturedGridFaces (PuncturedFaces RegularLocation)
open _root_.Purelib.Polynomial.Geometry.Grid renaming ClearGrid -> Grid
open _root_.Purelib.Polynomial.Geometry.Grid.ClearGrid (Cell)
open Purelib.Polynomial.Geometry.Grid.RowCircuitOrder
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits.BranchCellBank (CircuitPartition)
open Purelib.Polynomial.Geometry.Grid.CellBoundary (sumValues sumValues_append)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchCellBank curve branches
    higher}
  {faces : PuncturedFaces bank} {grid :
    Grid curve.polynomial (Ambient
    curve)}
  (included : Extension.CoordinateInclusion bank.grid grid)
  {frames : RootIsolation.SquareRoot.Grid.RootFrames grid} (edges :
    RootEdgeBank frames) (vertices :
    RootIsolation.SquareRoot.Grid.LiftedVertices.VertexBank grid)
  (reference : ∀ point, FromStates.ContainsVertex grid point →
    Riemann.Paths.OwnerLoopMonodromy.WindingOneLoop curve.polynomial point)
  {start : Data.Gaussian.Basic.Canonical} (member :
    FromStates.ContainsVertex bank.grid start)

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits.BranchCellBank.CircuitPartition

set_option genInjectivity false in
/-- One actual original regular-face boundary occurrence lifted on the enlarged grid.

Its retained cell location and arriving sheet identify the exact subdivided indexed word. -/
structure ResplitRegularOccurrence where
  /-- The original regular cell whose actual boundary is retained. -/ cell : Cell curve.polynomial
    (Ambient curve)
  /-- The retained original cell belongs to the original grid. -/ member : cell ∈ bank.grid.cells
  /-- The actual original regular-face location of this retained cell. -/ location : RegularLocation
    faces.regulars cell
  /-- The actual arriving sheet of this boundary occurrence on the enlarged grid. -/ sheet : Fin 2
  /-- The cached exact lifted indexed word on the enlarged grid. -/ word : List (OrientedEdge vertices.count)
  /-- The cached word is exactly the retained original boundary or kept product after resplitting on its actual sheet.
  -/
  word_eq : word = edges.indexedEdges vertices
    (included.resplit (CellBoundary.Cell.boundaryWalk cell member)
      (Cell.anchor_mem cell member)) sheet

constructive_injectivity ResplitRegularOccurrence

/-- Connector corrections contain no retained polygon area. -/
@[expose] def IsConnectorTerm : AreaTerm count → Prop
  | .polygon _ => False
  | .cross _ _ _ => True

/-- One factor is a subsequence of the retained regular boundaries, with their original sheets and order. The
subsequence bounds its multiplicity. -/
@[expose] def RegularFactor (regulars : List
  (ResplitRegularOccurrence
  (faces := faces) included edges vertices))
    (word : List (OrientedEdge vertices.count)) : Prop :=
  ∃ selected : List
    (ResplitRegularOccurrence
    (faces := faces) included edges vertices),
    selected.Sublist regulars ∧ word = selected.flatMap
      ResplitRegularOccurrence.word

/-- A retained cross-area correction with at least one factor drawn from an ordered sublist of actual regular boundary
occurrences. -/
@[expose] def RegularConnector (regulars : List
  (ResplitRegularOccurrence
  (faces := faces) included edges vertices)) :
    AreaTerm vertices.count → Prop
  | .polygon _ => False
  | .cross _ first last =>
    RegularFactor
    included edges vertices regulars first ∨
    RegularFactor
    included edges vertices regulars last

/-- An ordered extension of the retained regular-occurrence list preserves its actual connector-factor certificate. -/
theorem regularConnector_mono
    {first last : List
      (ResplitRegularOccurrence
      (faces := faces) included edges vertices)}
    (sublist : first.Sublist last) {term : AreaTerm vertices.count}
    (regular :
      RegularConnector
      included edges vertices first term) :
    RegularConnector
      included edges vertices last term := by
  cases term with
  | polygon => exact regular.elim
  | cross coefficient left right =>
      rcases regular with ⟨selected, present, equal⟩ | ⟨selected, present, equal⟩
      · exact Or.inl ⟨selected, present.trans sublist, equal⟩
      · exact Or.inr ⟨selected, present.trans sublist, equal⟩

set_option genInjectivity false in
/-- Final-sheet, word, value, area-split and connector-factor laws for `ResplitCompiled`. -/
structure ResplitCompiledLaws {tree : CellCircuits bank.grid start}
    (partition : CircuitPartition faces tree) (sheet finish : Fin 2)
    (word : List (OrientedEdge vertices.count))
    (regulars : List (ResplitRegularOccurrence (faces := faces) included edges vertices))
    (regularWord : List (OrientedEdge vertices.count))
    (areaTerms connectorTerms : List (AreaTerm vertices.count)) : Prop where
  /-- The original full circuit product reaches this exact retained final sheet. -/
  target_eq : RootEdgeBank.target edges (included.resplit tree.product member) sheet = finish
  /-- The retained kept circuit product reaches the same actual final sheet. -/
  kept_target_eq : RootEdgeBank.target edges (included.resplit partition.kept.product member) sheet = finish
  /-- The cached word is exactly the retained original boundary or kept product after resplitting on its actual sheet.
  -/
  word_eq : word = edges.indexedEdges vertices (included.resplit partition.kept.product member) sheet
  /-- The regular-word cache is exactly the retained occurrence-list flattening. -/
  regularWord_eq : regularWord = regulars.flatMap ResplitRegularOccurrence.word
  /-- The original full circuit value is the kept word value plus all actual regular boundary values. -/
  values : ∀ (value : OrientedEdge vertices.count → Data.Gaussian.Basic.Canonical),
    (∀ edge, value edge.reverse = -value edge) →
    edges.chainValue vertices value (included.resplit tree.product member) sheet =
      SewingRetraction.wordValue value word +
        CellBoundary.sumValues (fun occurrence => SewingRetraction.wordValue value occurrence.word) regulars
  /-- The original full circuit area is the kept word area plus every retained area correction. -/
  areas : ∀ (value : OrientedEdge vertices.count → Data.Gaussian.Basic.Canonical),
    (∀ edge, value edge.reverse = -value edge) →
    edges.chainArea vertices value (included.resplit tree.product member) sheet =
      RetracingWords.wordArea value word + AreaTerm.total value areaTerms
  /-- The complete retained correction separates into actual regular polygon areas and exact connector terms. -/
  area_split : ∀ value : OrientedEdge vertices.count → Data.Gaussian.Basic.Canonical,
    AreaTerm.total value areaTerms =
      CellBoundary.sumValues (fun occurrence => RetracingWords.wordArea value occurrence.word) regulars +
        AreaTerm.total value connectorTerms
  /-- Every retained connector has an actual regular factor with certified ordered-sublist multiplicity. -/
  connector_factors : ∀ term ∈ connectorTerms, RegularConnector included edges vertices regulars term

set_option genInjectivity false in
/-- The original ordered circuit partition evaluated on an enlarged grid with all regular areas and connector terms
retained.

Exact final-sheet, word, value and area readbacks preserve original occurrences and bound each connector's regular
factor by an actual ordered sublist. -/
structure ResplitCompiled {tree : CellCircuits bank.grid start}
    (partition : CircuitPartition faces tree) (sheet : Fin 2) where
  /-- The actual final sheet after the retained resplit circuit product. -/
  finish : Fin 2
  /-- The cached exact lifted indexed word on the enlarged grid. -/
  word : List (OrientedEdge vertices.count)
  /-- The original ordered regular boundary occurrences with their actual enlarged-grid words and sheets. -/
  regulars : List (ResplitRegularOccurrence (faces := faces) included edges vertices)
  /-- The cached concatenation of all actual retained regular boundary words. -/
  regularWord : List (OrientedEdge vertices.count)
  /-- The complete retained polygon and connector area corrections. -/
  areaTerms : List (AreaTerm vertices.count)
  /-- The retained cross terms remaining after actual regular polygon areas are separated. -/
  connectorTerms : List (AreaTerm vertices.count)
  /-- Final-sheet, word, value, area-split and connector-factor laws for this resplit compilation. -/
  laws : ResplitCompiledLaws included edges vertices member partition sheet finish word regulars regularWord
    areaTerms connectorTerms

constructive_injectivity ResplitCompiled

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits.BranchCellBank.CircuitPartition

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits.BranchCellBank.CircuitPartition
namespace ResplitCompiled

variable {included edges vertices member} {tree : CellCircuits
  bank.grid start}
  {partition : CircuitPartition
    faces tree} {sheet : Fin 2}

/-- The original full circuit product reaches this exact retained final sheet. -/
theorem target_eq (compiled : ResplitCompiled included edges vertices member partition sheet) :
    RootEdgeBank.target edges (included.resplit tree.product member) sheet = compiled.finish :=
  compiled.laws.target_eq

/-- The retained kept circuit product reaches the same actual final sheet. -/
theorem kept_target_eq (compiled : ResplitCompiled included edges vertices member partition sheet) :
    RootEdgeBank.target edges (included.resplit partition.kept.product member) sheet = compiled.finish :=
  compiled.laws.kept_target_eq

/-- The cached word is exactly the retained original boundary or kept product after resplitting on its actual sheet. -/
theorem word_eq (compiled : ResplitCompiled included edges vertices member partition sheet) :
    compiled.word = edges.indexedEdges vertices (included.resplit partition.kept.product member) sheet :=
  compiled.laws.word_eq

/-- The regular-word cache is exactly the retained occurrence-list flattening. -/
theorem regularWord_eq (compiled : ResplitCompiled included edges vertices member partition sheet) :
    compiled.regularWord = compiled.regulars.flatMap ResplitRegularOccurrence.word :=
  compiled.laws.regularWord_eq

/-- The original full circuit value is the kept word value plus all actual regular boundary values. -/
theorem values (compiled : ResplitCompiled included edges vertices member partition sheet) :
    ∀ (value : OrientedEdge vertices.count → Data.Gaussian.Basic.Canonical),
      (∀ edge, value edge.reverse = -value edge) →
      edges.chainValue vertices value (included.resplit tree.product member) sheet =
        SewingRetraction.wordValue value compiled.word +
          CellBoundary.sumValues (fun occurrence => SewingRetraction.wordValue value occurrence.word)
            compiled.regulars :=
  compiled.laws.values

/-- The original full circuit area is the kept word area plus every retained area correction. -/
theorem areas (compiled : ResplitCompiled included edges vertices member partition sheet) :
    ∀ (value : OrientedEdge vertices.count → Data.Gaussian.Basic.Canonical),
      (∀ edge, value edge.reverse = -value edge) →
      edges.chainArea vertices value (included.resplit tree.product member) sheet =
        RetracingWords.wordArea value compiled.word + AreaTerm.total value compiled.areaTerms :=
  compiled.laws.areas

/-- The complete retained correction separates into actual regular polygon areas and exact connector terms. -/
theorem area_split (compiled : ResplitCompiled included edges vertices member partition sheet) :
    ∀ value : OrientedEdge vertices.count → Data.Gaussian.Basic.Canonical,
      AreaTerm.total value compiled.areaTerms =
        CellBoundary.sumValues (fun occurrence => RetracingWords.wordArea value occurrence.word)
          compiled.regulars + AreaTerm.total value compiled.connectorTerms :=
  compiled.laws.area_split

/-- Every retained connector has an actual regular factor with certified ordered-sublist multiplicity. -/
theorem connector_factors (compiled : ResplitCompiled included edges vertices member partition sheet) :
    ∀ term ∈ compiled.connectorTerms, RegularConnector included edges vertices compiled.regulars term :=
  compiled.laws.connector_factors

/-- Every retained connector correction is a cross term and carries no independent polygon area. -/
theorem connector_only (compiled :
  ResplitCompiled
  included edges vertices member partition sheet)
    (term : AreaTerm vertices.count) (present : term ∈ compiled.connectorTerms) :
      IsConnectorTerm
      term := by
  have regular := compiled.connector_factors term present
  cases term with
  | polygon => exact regular.elim
  | cross => trivial

/-- The cached regular-word value is exactly the finite sum of its actual ordered occurrence values. -/
theorem regularWord_values (compiled :
  ResplitCompiled
  included edges vertices member partition sheet)
    (value : OrientedEdge vertices.count → Data.Gaussian.Basic.Canonical) :
    SewingRetraction.wordValue value compiled.regularWord = CellBoundary.sumValues (fun occurrence =>
      SewingRetraction.wordValue value occurrence.word) compiled.regulars := by
  rw [compiled.regularWord_eq]
  induction compiled.regulars with
  | nil => rfl
  | cons occurrence rest ih =>
      simp only [Flatten.flatMap_cons, SewingRetraction.wordValue_append, CellBoundary.sumValues, ih, -eq_self,
        -iff_self]
      rfl

/-- Retain one original regular circuit's arriving sheet, subdivided boundary polygon and exact stem cross correction.
-/
@[expose] def ofRegular {cell : Cell curve.polynomial (Ambient curve)} {onGrid : cell ∈ bank.grid.cells}
    {stem : Walks.Walk bank.grid start cell.box.anchor} (location : RegularLocation faces.regulars
      cell) :
    ResplitCompiled
      included edges vertices member (.regular (member := onGrid) (stem := stem) location) sheet := by
  rcases location with ⟨index, face, indexed, equal⟩
  cases equal
  let localSheet := RootEdgeBank.target edges (included.resplit stem (face.cell.anchor_mem face.member)) sheet
  let word := edges.indexedEdges vertices (included.resplit face.boundary (face.cell.anchor_mem face.member)) localSheet
  let stemWord := edges.indexedEdges vertices (included.resplit stem (face.cell.anchor_mem face.member)) sheet
  let occurrence :
    ResplitRegularOccurrence
    (faces := faces) included edges vertices :=
    ⟨face.cell, face.member, ⟨index, face, indexed, rfl⟩, localSheet, word, rfl⟩
  refine ⟨sheet, [], [occurrence], word, [.polygon word, .cross 2 stemWord word],
    [.cross 2 stemWord word],
    ⟨face.resplit_based_target included edges vertices reference stem member sheet, rfl, rfl,
      (Append.append_nil word).symm, ?_, ?_, ?_, ?_⟩⟩
  · intro value anti
    change edges.chainValue vertices value (included.resplit (stem.based face.boundary) member) sheet =
      0 + (edges.chainValue vertices value (included.resplit face.boundary (face.cell.anchor_mem face.member))
        localSheet + 0)
    rw [zero_add, add_zero]
    exact face.resplit_based_value included edges vertices reference stem member value anti sheet
  · intro value anti
    change edges.chainArea vertices value (included.resplit (stem.based face.boundary) member) sheet =
      0 + (RetracingWords.wordArea value word + (2 * BoundaryRibbon.area (SewingRetraction.wordValue value stemWord)
        (SewingRetraction.wordValue value word) + 0))
    rw [zero_add, add_zero]
    exact face.resplit_based_area included edges vertices reference stem member value anti sheet
  · intro value
    change RetracingWords.wordArea value word + (2 * BoundaryRibbon.area (SewingRetraction.wordValue value stemWord)
      (SewingRetraction.wordValue value word) + 0) =
      (RetracingWords.wordArea value word + 0) + (2 * BoundaryRibbon.area (SewingRetraction.wordValue value stemWord)
        (SewingRetraction.wordValue value word) + 0)
    simp only [add_zero, -eq_self, -iff_self]
    rfl
  · intro term belongs
    have same := Membership.mem_singleton.mp belongs
    cases same
    exact Or.inr ⟨[occurrence], List.Sublist.refl _, (Append.append_nil word).symm⟩

/-- Compose two retained circuit partitions on their actual successive sheets, preserving every regular polygon and all
resulting cross terms. -/
@[expose] def append {first last : CellCircuits bank.grid start}
    {firstPartition : CircuitPartition faces first} {lastPartition : CircuitPartition
      faces last}
    (initial :
      ResplitCompiled
      included edges vertices member firstPartition sheet)
    (final :
      ResplitCompiled
      included edges vertices member lastPartition initial.finish) :
    ResplitCompiled
      included edges vertices member (.append firstPartition lastPartition) sheet := by
  refine ⟨final.finish, initial.word ++ final.word, initial.regulars ++ final.regulars,
    initial.regularWord ++ final.regularWord,
    initial.areaTerms ++ final.areaTerms ++
      [.cross 1 initial.word final.regularWord, .cross 1 initial.regularWord final.word,
        .cross 1 initial.regularWord final.regularWord],
    initial.connectorTerms ++ final.connectorTerms ++
      [.cross 1 initial.word final.regularWord, .cross 1 initial.regularWord final.word,
        .cross 1 initial.regularWord final.regularWord],
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [CellCircuits.product, included.resplit_append _ _ member member, RootEdgeBank.target_append edges,
      initial.target_eq, final.target_eq]
  · rw [CircuitPartition.kept, CellCircuits.product, included.resplit_append _ _ member member,
      RootEdgeBank.target_append edges,
      initial.kept_target_eq, final.kept_target_eq]
  · rw [CircuitPartition.kept, CellCircuits.product, included.resplit_append _ _ member member,
      edges.indexedEdges_append,
      initial.kept_target_eq, ← initial.word_eq, ← final.word_eq]
  · rw [initial.regularWord_eq, final.regularWord_eq, Flatten.flatMap_append]
  · intro value anti
    rw [CellCircuits.product, included.resplit_append _ _ member member, RootEdgeBank.chainValue_append,
      initial.target_eq, initial.values value anti, final.values value anti, SewingRetraction.wordValue_append,
        CellBoundary.sumValues_append]
    ring1

  · intro value anti
    rw [CellCircuits.product, included.resplit_append _ _ member member, RootEdgeBank.chainArea_append,
      initial.target_eq, initial.areas value anti, final.areas value anti, initial.values value anti, final.values value
        anti,
      ← initial.regularWord_values value, ← final.regularWord_values value,
      RetracingWords.wordArea_append, AreaTerm.total_append, AreaTerm.total_append]
    simp only [AreaTerm.total, AreaTerm.evaluate, Int.cast_one, one_mul, add_zero,
      IncrementArea.area_add_left, IncrementArea.area_add_right, -eq_self, -iff_self]
    ring1
  · intro value
    rw [AreaTerm.total_append, AreaTerm.total_append, initial.area_split, final.area_split,
      CellBoundary.sumValues_append, AreaTerm.total_append, AreaTerm.total_append]
    ring1
  · intro term belongs
    rcases Membership.mem_append.mp belongs with belongs | belongs
    · rcases Membership.mem_append.mp belongs with belongs | belongs
      · exact
          regularConnector_mono
          included edges vertices (List.sublist_append_left _ _) (initial.connector_factors term belongs)
      · exact
          regularConnector_mono
          included edges vertices (List.sublist_append_right _ _) (final.connector_factors term belongs)
    · have choices : term = .cross 1 initial.word final.regularWord ∨
          term = .cross 1 initial.regularWord final.word ∨
          term = .cross 1 initial.regularWord final.regularWord := by
        cases Membership.mem_cons.mp belongs with
        | inl first => exact Or.inl first
        | inr tail =>
            cases Membership.mem_cons.mp tail with
            | inl second => exact Or.inr (Or.inl second)
            | inr last => exact Or.inr (Or.inr (Membership.mem_singleton.mp last))
      rcases choices with rfl | rfl | rfl
      · exact Or.inr ⟨final.regulars, List.sublist_append_right _ _, final.regularWord_eq⟩
      · exact Or.inl ⟨initial.regulars, List.sublist_append_left _ _, initial.regularWord_eq⟩
      · exact Or.inl ⟨initial.regulars, List.sublist_append_left _ _, initial.regularWord_eq⟩

end ResplitCompiled
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits.BranchCellBank.CircuitPartition

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits.BranchCellBank.CircuitPartition

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank in
/-- Reuse the original classification and branch order. No new cell classification, connector selection or branch
enumeration is performed. -/
@[expose] def compileResplit : {tree : CellCircuits bank.grid start} → (partition :
  CircuitPartition faces tree) → (sheet : Fin 2) →
    ResplitCompiled
      included edges vertices member partition sheet
  | _, .nil, sheet => ⟨sheet, [], [], [], [], [],
      ⟨rfl, rfl, rfl, rfl, fun _ _ => (add_zero _).symm, fun _ _ => (add_zero _).symm,
        fun _ => (add_zero _).symm, fun _ belongs => (List.not_mem_nil belongs).elim⟩⟩
  | _, .regular location, _ =>
    ResplitCompiled.ofRegular
    reference location
  | .cell cell onGrid stem, .hole _, sheet =>
      let walk := included.resplit
        (stem.based (CellBoundary.Cell.boundaryWalk cell onGrid)) member
      ⟨RootEdgeBank.target edges walk sheet, edges.indexedEdges vertices walk sheet, [], [], [], [],
        ⟨rfl, rfl, rfl, rfl, fun _ _ => (add_zero _).symm, fun _ _ => (add_zero _).symm,
          fun _ => (add_zero _).symm, fun _ belongs => (List.not_mem_nil belongs).elim⟩⟩
  | _, .append first last, sheet =>
      let initial :=
        compileResplit
        first sheet
      let final :=
        compileResplit
        last initial.finish
      initial.append final
termination_by structural _ partition _ => partition

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits.BranchCellBank.CircuitPartition

end

public section

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank.Ordered

open Purelib
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits.BranchCellBank
open Purelib.Integration.Path
open Purelib.Polynomial.Geometry.Grid
open Purelib.Riemann.Meshes
open Purelib.RootIsolation.SquareRoot.Grid.EdgeBank
open Purelib.RootIsolation.SquareRoot.Grid.RootEdgeBank
open Purelib.RootIsolation.SquareRoot.Grid (RootEdgeBank)
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.RetracingWords
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Data.List

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Curves.Hyperelliptic.Branches.Cuts (Ambient)
open Purelib.Topology.Mesh.RetracingWords (AreaTerm wordArea)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Sewing.SewingRetraction (wordValue)
open Purelib.Riemann.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open _root_.Purelib.Polynomial.Geometry.Grid renaming ClearGrid -> Grid
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid (BasedBranchBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank (Ordered)
open Purelib.Polynomial.Geometry.Grid.CellBoundary (sumValues)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {lifted : LiftedPuncturedGrid base} {bank :
    BasedBranchBank lifted}
    {sheet : Fin 2}
  (ordered :
    Ordered bank
    sheet) {grid : Grid curve.polynomial
    (Ambient curve)}
  (included : Extension.CoordinateInclusion base.bank.grid grid)
  {frames : RootIsolation.SquareRoot.Grid.RootFrames grid} (edges :
    RootEdgeBank frames) (vertices :
    RootIsolation.SquareRoot.Grid.LiftedVertices.VertexBank grid)
  (reference : ∀ point, FromStates.ContainsVertex grid point →
    Riemann.Paths.OwnerLoopMonodromy.WindingOneLoop curve.polynomial point)
  {newSheet : Fin 2}
  (compiled :
    CircuitPartition.ResplitCompiled
    included edges vertices
    (FramedBranchCellBank.baseMember base.bank)
    ordered.prepared.partition newSheet)

include reference

/-- The original physical exterior now consumes the original ordered classification on the enlarged mesh, retaining
every regular area term. -/
theorem resplit_exterior_areas (value : OrientedEdge vertices.count → Data.Gaussian.Basic.Canonical)
    (anti : ∀ edge, value edge.reverse = -value edge) :
    edges.chainArea vertices value (included.resplit base.bank.exterior (FramedBranchCellBank.baseMember base.bank))
      newSheet =
      RetracingWords.wordArea value compiled.word + AreaTerm.total value compiled.areaTerms := by
  have same := ordered.window.resplit_circuits_comparison included edges vertices reference
    (FramedBranchCellBank.baseMember base.bank)
  rw [← ordered.prepared.ordered.tree_eq, ordered.exterior_eq] at same
  exact (same.areas value anti newSheet).symm.trans (compiled.areas value anti)

/-- The period correction uses exactly the same retained regular words as the area comparison, with no separate ordering
or resampling. -/
theorem resplit_exterior_values (value : OrientedEdge vertices.count → Data.Gaussian.Basic.Canonical)
    (anti : ∀ edge, value edge.reverse = -value edge) :
    edges.chainValue vertices value (included.resplit base.bank.exterior (FramedBranchCellBank.baseMember base.bank))
      newSheet =
      SewingRetraction.wordValue value compiled.word + CellBoundary.sumValues (fun occurrence =>
        SewingRetraction.wordValue value occurrence.word) compiled.regulars := by
  have same := ordered.window.resplit_circuits_comparison included edges vertices reference
    (FramedBranchCellBank.baseMember base.bank)
  rw [← ordered.prepared.ordered.tree_eq, ordered.exterior_eq] at same
  exact (same.values value anti newSheet).symm.trans (compiled.values value anti)

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank.Ordered
