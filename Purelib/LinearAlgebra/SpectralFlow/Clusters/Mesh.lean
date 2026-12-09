module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.TwoCell

/-! Finite adjacent parameter-cell meshes on an original matrix piece. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic

variable {n : Nat} {piece : RawPiece n}

set_option genInjectivity false in
/-- A nonempty finite chain of adjacent original parameter cells.

The endpoint indices retain the exact displayed interval; each cell retains
its own bounds in the original piece. Cells may have zero width.
-/
inductive CellMesh (piece : RawPiece n) : Rational → Rational → Type where
  /-- One original parameter cell. -/
  | single (cell : ParameterCell piece) : CellMesh piece cell.lower cell.upper
  /-- Prepend an original cell whose upper endpoint is the tail's lower endpoint. -/
  | cons (cell : ParameterCell piece) {last : Rational} (tail : CellMesh piece cell.upper last) :
      CellMesh piece cell.lower last

/-- Concatenate adjacent meshes at their shared indexed endpoint. -/
@[expose] def CellMesh.append {l m u : Rational}
    (first : CellMesh piece l m) (rest : CellMesh piece m u) : CellMesh piece l u :=
  match first with
  | .single cell => .cons cell rest
  | .cons cell tail => .cons cell (tail.append rest)

/-- Read every original mesh cell in order. -/
@[expose] def CellMesh.cells : {first last : Rational} → CellMesh piece first last → List (ParameterCell piece)
  | _, _, .single cell => [cell]
  | _, _, .cons cell tail => cell :: tail.cells

/-- Concatenating two meshes appends their ordered cell lists. -/
theorem CellMesh.append_cells {l m u : Rational}
    (first : CellMesh piece l m) (rest : CellMesh piece m u) :
    (first.append rest).cells = first.cells ++ rest.cells := by
  induction first with
  | single cell => rfl
  | cons cell tail ih => exact congrArg (List.cons cell) (ih rest)

/-- The retained endpoints of a nonempty cell mesh are ordered. -/
theorem CellMesh.ordered {first last : Rational} (mesh : CellMesh piece first last) : first ≤ last := by
  induction mesh with
  | single cell => exact cell.ordered
  | cons cell tail ih => exact cell.ordered.trans ih

/-- Every rational point of the retained interval belongs to an original mesh cell. -/
theorem CellMesh.covers {first last : Rational} (mesh : CellMesh piece first last)
    (value : Rational) (inside : first ≤ value ∧ value ≤ last) :
    ∃ cell ∈ mesh.cells, cell.lower ≤ value ∧ value ≤ cell.upper := by
  induction mesh with
  | single cell => exact ⟨cell, List.Mem.head _, inside⟩
  | cons cell tail ih =>
    cases le_total value cell.upper with
    | inl before => exact ⟨cell, List.Mem.head _, inside.1, before⟩
    | inr after =>
      obtain ⟨found, member, bounds⟩ := ih ⟨after, inside.2⟩
      exact ⟨found, List.Mem.tail _ member, bounds⟩

/-- A cell mesh whose retained interval is exactly the original piece domain. -/
abbrev PieceCellMesh (piece : RawPiece n) := CellMesh piece piece.start piece.stop

/-- The original displayed piece interval is covered by its retained mesh cells. -/
theorem PieceCellMesh.covers (mesh : PieceCellMesh piece) (value : Rational)
    (inside : piece.start ≤ value ∧ value ≤ piece.stop) :
    ∃ cell ∈ mesh.cells, cell.lower ≤ value ∧ value ≤ cell.upper :=
  CellMesh.covers mesh value inside

/-- Read the first original cell of a nonempty mesh. -/
@[expose] def CellMesh.head : {first last : Rational} → CellMesh piece first last → ParameterCell piece
  | _, _, .single cell => cell
  | _, _, .cons cell _ => cell

/-- Concatenating two meshes preserves the first cell of the left mesh. -/
theorem CellMesh.append_head {l m u : Rational}
    (first : CellMesh piece l m) (rest : CellMesh piece m u) :
    (first.append rest).head = first.head := by
  cases first <;> rfl

/-- The first retained cell begins at the mesh's indexed lower endpoint. -/
theorem CellMesh.head_lower {first last : Rational} (mesh : CellMesh piece first last) :
    mesh.head.lower = first := by
  cases mesh <;> rfl

/-- Locate a rational parameter in an original cell of the finite mesh. -/
def CellMesh.locate : {first last : Rational} → (mesh : CellMesh piece first last) →
    (value : Rational) → first ≤ value ∧ value ≤ last →
    {cell : ParameterCell piece // cell ∈ mesh.cells ∧ cell.lower ≤ value ∧ value ≤ cell.upper}
  | _, _, .single cell, _, inside => ⟨cell, List.Mem.head _, inside⟩
  | _, _, .cons cell tail, value, inside =>
    if before : value ≤ cell.upper then
      ⟨cell, List.Mem.head _, inside.1, before⟩
    else
      let found := tail.locate value ⟨(le_total value cell.upper).resolve_left before, inside.2⟩
      ⟨found.val, List.Mem.tail _ found.property.1, found.property.2⟩

/-- Read the ordered adjacent pairs of original mesh cells. -/
@[expose] def CellMesh.adjacencies : {first last : Rational} →
    CellMesh piece first last → List (ParameterCell piece × ParameterCell piece)
  | _, _, .single _ => []
  | _, _, .cons cell tail => (cell, tail.head) :: tail.adjacencies

variable {hermitian : CoefficientHermitian piece} {left right : Rational}
variable {epsilon : Rational} (positive : 0 < epsilon) (budget : Nat)
variable (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
variable (proper : (spectralRectangle left right height ordered heightPositive).Proper)

/-- The existing cell attempt specialized to its full original parameter interval. -/
abbrev FullCellPreparation (cell : ParameterCell piece) :=
  CellCountPreparation positive budget ordered height heightPositive proper
    (hermitian := hermitian) (cell := cell) cell.upper ⟨cell.ordered, le_rfl⟩

set_option genInjectivity false in
/-- One actual finite preparation for every cell of an original mesh. -/
inductive MeshPreparation : {first last : Rational} → CellMesh piece first last → Type 1 where
  /-- Retain the actual preparation of the last cell. -/
  | single {cell : ParameterCell piece}
      (prepared : FullCellPreparation positive budget ordered height heightPositive proper
        (hermitian := hermitian) cell) :
      MeshPreparation (.single cell)
  /-- Retain the actual preparation and every remaining mesh attempt. -/
  | cons {cell : ParameterCell piece} {last : Rational} {tail : CellMesh piece cell.upper last}
      (prepared : FullCellPreparation positive budget ordered height heightPositive proper
        (hermitian := hermitian) cell)
      (rest : MeshPreparation tail) : MeshPreparation (.cons cell tail)

/-- Read the cached upper spectrum when the original cell's boundary attempts paid. -/
@[expose] def FullCellPreparation.upperSpectrum {cell : ParameterCell piece}
    (prepared : FullCellPreparation positive budget ordered height heightPositive proper
      (hermitian := hermitian) cell) :
    Option {spectrum : BoxSpectrum piece cell.upper // spectrum = BoxSpectrum.prepare piece cell.upper} :=
  match prepared.outcome with
  | .leftUnpaid _ => none
  | .rightUnpaid _ => none
  | .paid _ _ _ _ _ _ _ _ _ _ spectrum spectrumEq _ _ => some ⟨spectrum, spectrumEq⟩

/-- Prepare the original cell, using its retained lower spectrum when available. -/
@[expose] def prepareFullCell (cell : ParameterCell piece)
    (cached : Option {spectrum : BoxSpectrum piece cell.lower //
      spectrum = BoxSpectrum.prepare piece cell.lower}) :
    FullCellPreparation positive budget ordered height heightPositive proper (hermitian := hermitian) cell :=
  match cached with
  | none => prepareCellCount positive budget ordered height heightPositive proper
      (hermitian := hermitian) (cell := cell) cell.upper ⟨cell.ordered, le_rfl⟩
  | some spectrum => prepareCellCountWithSpectrum positive budget ordered height heightPositive proper
      (hermitian := hermitian) (cell := cell) cell.upper ⟨cell.ordered, le_rfl⟩ spectrum.val spectrum.property

/-- Prepare every mesh cell by structural recursion, reusing each available join spectrum. -/
@[expose] def prepareMeshFrom : {first last : Rational} → (mesh : CellMesh piece first last) →
    Option {spectrum : BoxSpectrum piece first // spectrum = BoxSpectrum.prepare piece first} →
    MeshPreparation positive budget ordered height heightPositive proper (hermitian := hermitian) mesh
  | _, _, .single cell, cached =>
      .single (prepareFullCell positive budget ordered height heightPositive proper cell cached)
  | _, _, .cons cell tail, cached =>
      let prepared := prepareFullCell positive budget ordered height heightPositive proper cell cached
      .cons prepared (prepareMeshFrom tail
        (prepared.upperSpectrum positive budget ordered height heightPositive proper))

/-- Prepare a whole retained mesh, including every unpaid or unresolved cell. -/
@[expose] def prepareMesh {first last : Rational} (mesh : CellMesh piece first last) :
    MeshPreparation positive budget ordered height heightPositive proper (hermitian := hermitian) mesh :=
  prepareMeshFrom positive budget ordered height heightPositive proper mesh none

/-- Read each cell's original pair of counts, preserving unresolved cells in place. -/
@[expose] def MeshPreparation.counts : {first last : Rational} → {mesh : CellMesh piece first last} →
    MeshPreparation positive budget ordered height heightPositive proper (hermitian := hermitian) mesh →
      List (Option (Nat × Nat))
  | _, _, _, .single prepared => [prepared.outcome.counts]
  | _, _, _, .cons prepared rest => prepared.outcome.counts ::
      rest.counts

/-- The count readback retains one outcome for every original mesh cell. -/
theorem MeshPreparation.counts_length {first last : Rational} {mesh : CellMesh piece first last}
    (prepared : MeshPreparation positive budget ordered height heightPositive proper (hermitian := hermitian) mesh) :
    (prepared.counts positive budget ordered height heightPositive proper).length = mesh.cells.length := by
  induction prepared with
  | single => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

/-- Read the first actual retained cell preparation without recomputing it. -/
def MeshPreparation.head : {first last : Rational} → {mesh : CellMesh piece first last} →
    MeshPreparation positive budget ordered height heightPositive proper (hermitian := hermitian) mesh →
      FullCellPreparation positive budget ordered height heightPositive proper (hermitian := hermitian) mesh.head
  | _, _, _, .single prepared => prepared
  | _, _, _, .cons prepared _ => prepared

set_option genInjectivity false in
/-- An adjacent pair of original cells and their actual retained preparations. -/
structure MeshLink where
  /-- The first original cell. -/
  firstCell : ParameterCell piece
  /-- The immediately following original cell. -/
  secondCell : ParameterCell piece
  /-- The retained preparations at the shared endpoint. -/
  pair : TwoCellPreparation positive budget ordered height heightPositive proper
    (hermitian := hermitian) (firstCell := firstCell) (secondCell := secondCell)

/-- Form one link from a cell preparation and its retained successor. -/
def MeshLink.ofSuccessor {cell : ParameterCell piece} {last : Rational}
    {tail : CellMesh piece cell.upper last}
    (prepared : FullCellPreparation positive budget ordered height heightPositive proper
      (hermitian := hermitian) cell)
    (rest : MeshPreparation positive budget ordered height heightPositive proper
      (hermitian := hermitian) tail) :
    MeshLink positive budget ordered height heightPositive proper (hermitian := hermitian) :=
  ⟨cell, tail.head, ⟨tail.head_lower.symm, prepared,
    rest.head positive budget ordered height heightPositive proper⟩⟩

/-- Enumerate all adjacent pairs from the actual retained mesh preparations. -/
def MeshPreparation.links : {first last : Rational} → {mesh : CellMesh piece first last} →
    MeshPreparation positive budget ordered height heightPositive proper (hermitian := hermitian) mesh →
      List (MeshLink positive budget ordered height heightPositive proper (hermitian := hermitian))
  | _, _, _, .single _ => []
  | _, _, _, .cons prepared rest =>
      MeshLink.ofSuccessor positive budget ordered height heightPositive proper prepared rest :: rest.links

/-- Every adjacent original pair occurs exactly once, in mesh order. -/
theorem MeshPreparation.links_cells {first last : Rational} {mesh : CellMesh piece first last}
    (prepared : MeshPreparation positive budget ordered height heightPositive proper (hermitian := hermitian) mesh) :
    (prepared.links positive budget ordered height heightPositive proper).map
      (fun link => (link.firstCell, link.secondCell)) = mesh.adjacencies := by
  induction prepared with
  | single => rfl
  | cons _ _ ih => exact congrArg (List.cons _) ih

/-- Read every actual adjacent join classification, retaining unresolved joins. -/
def MeshPreparation.joinClasses {first last : Rational} {mesh : CellMesh piece first last}
    (prepared : MeshPreparation positive budget ordered height heightPositive proper (hermitian := hermitian) mesh) :
    List (Option (List OverlapClass)) :=
  (prepared.links positive budget ordered height heightPositive proper).map fun link =>
    link.pair.joinClasses positive budget ordered height heightPositive proper

/-- A resolved adjacent link transports the actual two cells' four counts. -/
theorem MeshLink.counts_transport
    (link : MeshLink positive budget ordered height heightPositive proper (hermitian := hermitian))
    (a b c d : Nat) (firstResolved : link.pair.first.outcome.counts = some (a, b))
    (secondResolved : link.pair.second.outcome.counts = some (c, d)) : a = b ∧ b = c ∧ c = d :=
  link.pair.counts_transport positive budget ordered height heightPositive proper a b c d firstResolved secondResolved

/-- The first retained cell's actual count occurs in the mesh count list. -/
theorem MeshPreparation.head_count_mem {first last : Rational} {mesh : CellMesh piece first last}
    (prepared : MeshPreparation positive budget ordered height heightPositive proper (hermitian := hermitian) mesh) :
    (prepared.head positive budget ordered height heightPositive proper).outcome.counts ∈
      prepared.counts positive budget ordered height heightPositive proper := by
  cases prepared with
  | single => exact List.Mem.head _
  | cons => exact List.Mem.head _

/-- Every resolved cell count on one retained mesh is the same.

The resolution hypothesis only states that each actual outcome returned a
count. Equality follows from the retained cell and adjacent-link comparisons.
-/
theorem MeshPreparation.counts_uniform {first last : Rational} {mesh : CellMesh piece first last}
    (prepared : MeshPreparation positive budget ordered height heightPositive proper (hermitian := hermitian) mesh)
    (resolved : ∀ reading ∈ prepared.counts positive budget ordered height heightPositive proper,
      ∃ a b, reading = some (a, b)) :
    ∃ value, ∀ reading ∈ prepared.counts positive budget ordered height heightPositive proper,
      reading = some (value, value) := by
  induction prepared with
  | single cell =>
    obtain ⟨a, b, reading⟩ := resolved _ (List.Mem.head _)
    have same := cell.outcome.counts_eq positive budget ordered height heightPositive proper
      cell.leftBoundary cell.rightBoundary _ _ a b reading
    cases same
    exact ⟨a, fun _ member => by cases member with | head => exact reading | tail _ impossible => cases impossible⟩
  | cons cell rest ih =>
    obtain ⟨a, b, firstReading⟩ := resolved _ (List.Mem.head _)
    have restResolved : ∀ reading ∈ rest.counts positive budget ordered height heightPositive proper,
        ∃ a b, reading = some (a, b) := fun reading member => resolved reading (List.Mem.tail _ member)
    obtain ⟨value, uniform⟩ := ih restResolved
    have nextReading := uniform _ (rest.head_count_mem positive budget ordered height heightPositive proper)
    let link := MeshLink.ofSuccessor positive budget ordered height heightPositive proper cell rest
    have transported := link.counts_transport positive budget ordered height heightPositive proper
      a b value value firstReading nextReading
    have firstUniform : cell.outcome.counts = some (value, value) := by
      rw [firstReading, transported.1, transported.2.1]
    refine ⟨value, ?_⟩
    intro reading member
    cases member with
    | head => exact firstUniform
    | tail _ member => exact uniform reading member

end Purelib.LinearAlgebra.SpectralFlow.Clusters

end
