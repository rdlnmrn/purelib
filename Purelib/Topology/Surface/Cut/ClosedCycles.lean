module

public import Purelib.Topology.Surface.Cut.BoundaryWord.Closed.Normalization
public import Purelib.Topology.Surface.Sewing.ChordCycleBank
import Purelib.Topology.Surface.Sewing.CutCycleChains
public import Purelib.LinearAlgebra.Alternating.Reduction.CycleRows
public import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Projected chord cycles and normalized integral rows of the same complete cut -/

public section

namespace Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.Normalization

open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.CutCycleChains (CutCycleChain)
open Purelib.LinearAlgebra (Matrix)
open Purelib.LinearAlgebra.Alternating.Reduction (cycleRows)

variable {source target : Nat} {labels : Fin source → Fin target} {edges : List (OrientedEdge source)}
  {retained : ClosedCutWord labels edges}

/-- Original chord paths and the integral cycle rows of the same saved normalization.

The anchor is that of the supplied cut boundary. The matrix remains the
inverse dual row bank of the saved normal form, over the same alphabet.
-/
abbrev Cycles (normal : retained.Normalization) (anchor : Fin source) :=
  {bank : ChordCycleBank retained.word // bank.anchor = anchor} ×
    {weights : Matrix.IntegralMatrix retained.word.alphabet.count //
      weights = cycleRows normal.2.normal.reduction}

/-- Build the original chord and weight banks once from this cut and its retained normal form. -/
def prepareCycles (normal : retained.Normalization) {anchor : Fin source}
    (closed : PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor) : normal.Cycles anchor :=
  let chords := ChordCycleBank.build retained.word closed
  let weights := cycleRows normal.2.normal.reduction
  ⟨⟨chords, ChordCycleBank.build_anchor retained.word closed⟩, ⟨weights, rfl⟩⟩

namespace Cycles

variable {normal : retained.Normalization} {anchor : Fin source}

/-- Read one normalized row using the shared literal chord paths and its cached coefficients. -/
def row (cycles : normal.Cycles anchor) (index : Fin retained.word.alphabet.count) :
    CutCycleChain labels (edges.map (VertexSewing.OrientedEdge.map labels)) :=
  ⟨retained.word.alphabet.count, cycles.1.val.cycles, cycles.2.val index⟩

/-- Read the row's exact original component bank and stored integral coefficients. -/
theorem row_eq (cycles : normal.Cycles anchor) (index : Fin retained.word.alphabet.count) :
    cycles.row index = ⟨retained.word.alphabet.count, cycles.1.val.cycles, cycles.2.val index⟩ := (rfl)

/-- A retained normalized row closes in the actual projected cut-edge chain. -/
theorem row_boundary_zero (cycles : normal.Cycles anchor)
    (index : Fin retained.word.alphabet.count) (vertex : Fin target) :
    (cycles.row index).boundary vertex = 0 :=
  (cycles.row index).boundary_zero vertex

/-- Read both oriented cycle chains of an actual saved pivot.

The first chain is the negated second pivot row. The second chain is
the first pivot row. The index is the retained pivot-list position.
-/
def handle (cycles : normal.Cycles anchor) (index : Fin normal.2.pivots.length) :
    CutCycleChain labels (edges.map (VertexSewing.OrientedEdge.map labels)) ×
      CutCycleChain labels (edges.map (VertexSewing.OrientedEdge.map labels)) :=
  let pivot := normal.2.pivots[index.val]'index.isLt
  ((cycles.row pivot.2).negate, cycles.row pivot.1)

/-- The two oriented chains use exactly the two original rows of the stored pivot. -/
theorem handle_eq (cycles : normal.Cycles anchor) (index : Fin normal.2.pivots.length) :
    let pivot := normal.2.pivots[index.val]'index.isLt
    cycles.handle index = ((cycles.row pivot.2).negate, cycles.row pivot.1) := (rfl)

end Cycles
end Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.Normalization

namespace Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord

open Purelib.Topology.Polygon.Stokes (OrientedEdge)

variable {source target : Nat}

/-- A complete original cut word with the same cached normal form and projected cycle rows. -/
abbrev CyclePreparation (labels : Fin source → Fin target) (edges : List (OrientedEdge source)) (anchor : Fin source) :=
  (retained : ClosedCutWord labels edges) × (normal : retained.Normalization) × normal.Cycles anchor

end Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord

end
