module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Mesh
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Chain
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Location
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Specialization

/-! Preparing original cell meshes along a checked path of matrix pieces. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic

variable {n : Nat}

/-- The same evaluated matrix at an original join has the same characteristic polynomial. -/
theorem join_characteristic {first next : RawPiece n}
    (entries : ∀ row column, first.eval first.stop row column = next.eval next.start row column) :
    atParameter first.entries ⟨first.stop, 0⟩ = atParameter next.entries ⟨next.start, 0⟩ := by
  unfold atParameter
  rw [normalize_specialization_eq_determinant, normalize_specialization_eq_determinant]
  change (Purelib.LinearAlgebra.PolynomialMatrix.Determinant.determinant n
      (Purelib.LinearAlgebra.PolynomialMatrix.Pencil.coefficients (first.eval first.stop))).normalize =
    (Purelib.LinearAlgebra.PolynomialMatrix.Determinant.determinant n
      (Purelib.LinearAlgebra.PolynomialMatrix.Pencil.coefficients (next.eval next.start))).normalize
  rw [join_matrix_eq entries]

/-- Resolved counts agree across an actual matrix join, without identifying the two root owners. -/
theorem counts_transport_across_piece_join {first next : RawPiece n}
    {firstHermitian : CoefficientHermitian first} {nextHermitian : CoefficientHermitian next}
    {firstCell : ParameterCell first} {nextCell : ParameterCell next}
    {left right epsilon : Rational} (positive : 0 < epsilon) (budget : Nat)
    (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    (firstPrepared : FullCellPreparation positive budget ordered height heightPositive proper
      (hermitian := firstHermitian) firstCell)
    (nextPrepared : FullCellPreparation positive budget ordered height heightPositive proper
      (hermitian := nextHermitian) nextCell)
    (firstEnd : firstCell.upper = first.stop) (nextStart : nextCell.lower = next.start)
    (entries : ∀ row column, first.eval first.stop row column = next.eval next.start row column)
    (a b c d : Nat) (firstResolved : firstPrepared.outcome.counts = some (a, b))
    (nextResolved : nextPrepared.outcome.counts = some (c, d)) : a = b ∧ b = c ∧ c = d := by
  have firstEq := firstPrepared.outcome.counts_eq positive budget ordered height heightPositive proper
    firstPrepared.leftBoundary firstPrepared.rightBoundary firstCell.upper ⟨firstCell.ordered, le_rfl⟩
    a b firstResolved
  have nextEq := nextPrepared.outcome.counts_eq positive budget ordered height heightPositive proper
    nextPrepared.leftBoundary nextPrepared.rightBoundary nextCell.upper ⟨nextCell.ordered, le_rfl⟩
    c d nextResolved
  have firstWinding := CellCountOutcome.windings_of_counts positive budget ordered height heightPositive proper
    firstCell.upper ⟨firstCell.ordered, le_rfl⟩ firstPrepared.leftBoundary firstPrepared.rightBoundary
    firstPrepared.outcome a b firstResolved
  have nextWinding := CellCountOutcome.windings_of_counts positive budget ordered height heightPositive proper
    nextCell.upper ⟨nextCell.ordered, le_rfl⟩ nextPrepared.leftBoundary nextPrepared.rightBoundary
    nextPrepared.outcome c d nextResolved
  have middle : (4 : Int) * (b : Int) = 4 * (c : Int) := by
    rw [← firstWinding.2, ← nextWinding.1, firstEnd, nextStart, join_characteristic entries]
  exact ⟨firstEq, nat_eq_of_four_mul_eq middle, nextEq⟩

set_option genInjectivity false in
/-- One full-domain cell mesh for each original piece, in original list order. -/
inductive PieceMeshes : List (RawPiece n) → Type where
  /-- The empty piece list has no meshes. -/
  | nil : PieceMeshes []
  /-- Retain the head piece's own mesh and all original tail meshes. -/
  | cons {piece tail} (mesh : PieceCellMesh piece) (rest : PieceMeshes tail) : PieceMeshes (piece :: tail)

/-- Read the mesh of the original piece selected by a retained path location. -/
@[expose] def PieceMeshes.atLocation : {pieces : List (RawPiece n)} → (meshes : PieceMeshes pieces) →
    {value : Rational} → (location : Location pieces value) → PieceCellMesh (pieces.get location.index)
  | _, .cons mesh _, _, .here _ _ => mesh
  | _, .cons _ rest, _, .later location => rest.atLocation location

/-- Locate a rational path parameter in a cell owned by its original indexed piece. -/
def PieceMeshes.locate : {pieces : List (RawPiece n)} → (meshes : PieceMeshes pieces) →
    {value : Rational} → (location : Location pieces value) →
    {cell : ParameterCell (pieces.get location.index) //
      cell ∈ (meshes.atLocation location).cells ∧ cell.lower ≤ value ∧ value ≤ cell.upper}
  | _, .cons mesh _, _, .here lower upper =>
      let found := mesh.locate _ ⟨lower, upper⟩
      ⟨found.val, found.property⟩
  | _, .cons _ rest, _, .later location => rest.locate location

/-- Locate a rational parameter on the checked path in an actual retained piece and mesh cell. -/
def PieceMeshes.locateOnPath {piece : RawPiece n} {tail : List (RawPiece n)}
    (meshes : PieceMeshes (piece :: tail)) (chain : Chain (piece :: tail)) (value : Rational)
    (lower : piece.start ≤ value) (upper : value ≤ chain.lastPiece.stop) :
    Σ location : Location (piece :: tail) value,
      {cell : ParameterCell ((piece :: tail).get location.index) //
        cell ∈ (meshes.atLocation location).cells ∧ cell.lower ≤ value ∧ value ≤ cell.upper} :=
  let location := chain.locate value lower upper
  ⟨location, meshes.locate location⟩

/-- Read the final original cell of a nonempty mesh. -/
@[expose] def CellMesh.last {piece : RawPiece n} : {first last : Rational} →
    CellMesh piece first last → ParameterCell piece
  | _, _, .single cell => cell
  | _, _, .cons _ tail => tail.last

/-- The final original cell ends at the mesh's indexed upper endpoint. -/
theorem CellMesh.last_upper {piece : RawPiece n} {first last : Rational}
    (mesh : CellMesh piece first last) : mesh.last.upper = last := by
  induction mesh with
  | single => rfl
  | cons _ _ ih => exact ih

variable {left right epsilon : Rational} (positive : 0 < epsilon) (budget : Nat)
variable (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
variable (proper : (spectralRectangle left right height ordered heightPositive).Proper)

/-- Read the final actual preparation without repeating its cell attempt. -/
def MeshPreparation.last {piece : RawPiece n} {hermitian : CoefficientHermitian piece} :
    {first last : Rational} → {mesh : CellMesh piece first last} →
    MeshPreparation positive budget ordered height heightPositive proper (hermitian := hermitian) mesh →
    FullCellPreparation positive budget ordered height heightPositive proper (hermitian := hermitian) mesh.last
  | _, _, _, .single prepared => prepared
  | _, _, _, .cons _ rest => rest.last

/-- The final retained cell's actual count occurs in the mesh count list. -/
theorem MeshPreparation.last_count_mem {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {first last : Rational} {mesh : CellMesh piece first last}
    (prepared : MeshPreparation positive budget ordered height heightPositive proper (hermitian := hermitian) mesh) :
    (prepared.last positive budget ordered height heightPositive proper).outcome.counts ∈
      prepared.counts positive budget ordered height heightPositive proper := by
  induction prepared with
  | single => exact List.Mem.head _
  | cons _ _ ih => exact List.Mem.tail _ ih

set_option genInjectivity false in
/-- Every original path piece retains its own mesh preparation and unresolved outcomes. -/
inductive PathMeshAttempts : List (RawPiece n) → Type 1 where
  /-- No pieces remain. -/
  | nil : PathMeshAttempts []
  /-- Retain the head's original Hermitian proof, mesh attempt, and all tail attempts. -/
  | cons {piece tail} (hermitian : CoefficientHermitian piece) (mesh : PieceCellMesh piece)
      (prepared : MeshPreparation positive budget ordered height heightPositive proper
        (hermitian := hermitian) mesh)
      (rest : PathMeshAttempts tail) : PathMeshAttempts (piece :: tail)

/-- Prepare each supplied original mesh using the Hermitian evidence of the checked path. -/
@[expose] def preparePathMeshes : {pieces : List (RawPiece n)} →
    (chain : Chain pieces) → PieceMeshes pieces →
    PathMeshAttempts positive budget ordered height heightPositive proper pieces
  | _, .single _ hermitian, .cons mesh .nil =>
    .cons hermitian mesh (prepareMesh positive budget ordered height heightPositive proper
      (hermitian := hermitian) mesh) .nil
  | _, .cons _ hermitian _ _ rest, .cons mesh tail =>
    .cons hermitian mesh (prepareMesh positive budget ordered height heightPositive proper
      (hermitian := hermitian) mesh) (preparePathMeshes rest tail)

/-- Read each piece's cell count outcomes in the original path order. -/
@[expose] def PathMeshAttempts.counts : {pieces : List (RawPiece n)} →
    PathMeshAttempts positive budget ordered height heightPositive proper pieces → List (List (Option (Nat × Nat)))
  | _, .nil => []
  | _, .cons _ _ prepared rest =>
    prepared.counts positive budget ordered height heightPositive proper :: rest.counts

/-- Every original piece has exactly one retained list of cell outcomes. -/
theorem PathMeshAttempts.counts_length {pieces : List (RawPiece n)}
    (attempts : PathMeshAttempts positive budget ordered height heightPositive proper pieces) :
    (attempts.counts positive budget ordered height heightPositive proper).length = pieces.length := by
  induction attempts with
  | nil => rfl
  | cons _ _ _ _ ih => exact congrArg Nat.succ ih

set_option genInjectivity false in
/-- Endpoint-matching, matrix-equality, Hermitian and boundary-alignment laws at a path-piece join. -/
structure PieceJoinAttemptLaws (first next : RawPiece n)
    (firstCell : ParameterCell first) (nextCell : ParameterCell next) : Prop where
  /-- The original pieces meet at the same parameter. -/
  bounds : first.stop = next.start
  /-- The original matrices agree entrywise at that parameter. -/
  entries : ∀ row column, first.eval first.stop row column = next.eval next.start row column
  /-- Hermitian evidence from the checked first piece. -/
  firstHermitian : CoefficientHermitian first
  /-- Hermitian evidence from the checked next piece. -/
  nextHermitian : CoefficientHermitian next
  /-- The first cell reaches its original piece's endpoint. -/
  firstEnd : firstCell.upper = first.stop
  /-- The next cell starts at its original piece's endpoint. -/
  nextStart : nextCell.lower = next.start

set_option genInjectivity false in
/-- The two original cell attempts and exact matrix equality at a path-piece join.

Both original spectral owners remain in their own preparations. A correspondence
between their root indices is not asserted by this retained join.
-/
structure PieceJoinAttempt where
  /-- The first original piece. -/
  first : RawPiece n
  /-- The next original piece. -/
  next : RawPiece n
  /-- The final original cell of the first piece. -/
  firstCell : ParameterCell first
  /-- The first original cell of the next piece. -/
  nextCell : ParameterCell next
  /-- Endpoint-matching, matrix-equality, Hermitian and boundary-alignment laws at the join. -/
  laws : PieceJoinAttemptLaws first next firstCell nextCell
  /-- The retained attempt on the first original cell. -/
  firstPrepared : FullCellPreparation positive budget ordered height heightPositive proper
    (hermitian := laws.firstHermitian) firstCell
  /-- The retained attempt on the next original cell. -/
  nextPrepared : FullCellPreparation positive budget ordered height heightPositive proper
    (hermitian := laws.nextHermitian) nextCell

namespace PieceJoinAttempt

variable {positive : 0 < epsilon} {budget : Nat}
variable {ordered : left ≤ right} {height : Rational} {heightPositive : 0 < height}
variable {proper : (spectralRectangle left right height ordered heightPositive).Proper}

/-- The original pieces meet at the same parameter. -/
theorem bounds (join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper) :
    join.first.stop = join.next.start :=
  join.laws.bounds

/-- The original matrices agree entrywise at that parameter. -/
theorem entries (join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper) :
    ∀ row column, join.first.eval join.first.stop row column = join.next.eval join.next.start row column :=
  join.laws.entries

/-- Hermitian evidence from the checked first piece. -/
theorem firstHermitian (join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper) :
    CoefficientHermitian join.first :=
  join.laws.firstHermitian

/-- Hermitian evidence from the checked next piece. -/
theorem nextHermitian (join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper) :
    CoefficientHermitian join.next :=
  join.laws.nextHermitian

/-- The first cell reaches its original piece's endpoint. -/
theorem firstEnd (join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper) :
    join.firstCell.upper = join.first.stop :=
  join.laws.firstEnd

/-- The next cell starts at its original piece's endpoint. -/
theorem nextStart (join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper) :
    join.nextCell.lower = join.next.start :=
  join.laws.nextStart

end PieceJoinAttempt

/-- Read the two original join-spectrum owner counts when the first target spectrum is retained. -/
def PieceJoinAttempt.ownerCounts
    (join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper) : Option (Nat × Nat) :=
  let first : Option {spectrum : BoxSpectrum join.first join.firstCell.upper //
      spectrum = BoxSpectrum.prepare join.first join.firstCell.upper} :=
    FullCellPreparation.upperSpectrum (piece := join.first) (hermitian := join.firstHermitian)
      (cell := join.firstCell) positive budget ordered height heightPositive proper join.firstPrepared
  first.map fun spectrum => (spectrum.val.indices.length, join.nextPrepared.leftBoundary.spectrum.indices.length)

/-- Resolved counts agree on both sides of this actual original-piece join. -/
theorem PieceJoinAttempt.counts_transport
    (join : PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper)
    (a b c d : Nat) (firstResolved : join.firstPrepared.outcome.counts = some (a, b))
    (nextResolved : join.nextPrepared.outcome.counts = some (c, d)) : a = b ∧ b = c ∧ c = d :=
  counts_transport_across_piece_join positive budget ordered height heightPositive proper
    join.firstPrepared join.nextPrepared join.firstEnd join.nextStart join.entries a b c d firstResolved nextResolved

/-- Retain every original piece join and both adjacent cell attempts in path order. -/
def PathMeshAttempts.joins : {pieces : List (RawPiece n)} → (chain : Chain pieces) →
    PathMeshAttempts positive budget ordered height heightPositive proper pieces →
    List (PieceJoinAttempt (n := n) positive budget ordered height heightPositive proper)
  | _, .single _ _, .cons _ _ _ .nil => []
  | _, .cons _ _ bounds entries rest, .cons firstHermitian firstMesh firstPrepared
      (.cons nextHermitian nextMesh nextPrepared tail) =>
    { first := _
      next := _
      firstCell := firstMesh.last
      nextCell := nextMesh.head
      laws :=
        { bounds := bounds
          entries := entries
          firstHermitian := firstHermitian
          nextHermitian := nextHermitian
          firstEnd := firstMesh.last_upper
          nextStart := nextMesh.head_lower }
      firstPrepared := firstPrepared.last positive budget ordered height heightPositive proper
      nextPrepared := nextPrepared.head positive budget ordered height heightPositive proper } ::
      PathMeshAttempts.joins rest (.cons nextHermitian nextMesh nextPrepared tail)

/-- Read the adjacent original piece pairs in their original order. -/
@[expose] def pieceAdjacencies : List (RawPiece n) → List (RawPiece n × RawPiece n)
  | [] => []
  | [_] => []
  | first :: next :: tail => (first, next) :: pieceAdjacencies (next :: tail)

/-- The retained joins enumerate exactly the adjacent original piece pairs. -/
theorem PathMeshAttempts.joins_pieces {pieces : List (RawPiece n)} (chain : Chain pieces)
    (attempts : PathMeshAttempts positive budget ordered height heightPositive proper pieces) :
    (attempts.joins positive budget ordered height heightPositive proper chain).map
      (fun join => (join.first, join.next)) = pieceAdjacencies pieces := by
  induction chain with
  | single _ _ =>
    cases attempts with
    | cons _ _ _ rest => cases rest; rfl
  | cons _ _ _ _ rest ih =>
    cases attempts with
    | cons _ _ _ tail =>
      cases tail with
      | cons hermitian mesh prepared remaining =>
        exact congrArg (List.cons _) (ih (.cons hermitian mesh prepared remaining))

/-- Every adjacent pair in a nonempty checked path has one retained join attempt. -/
theorem PathMeshAttempts.joins_length {pieces : List (RawPiece n)} (chain : Chain pieces)
    (attempts : PathMeshAttempts positive budget ordered height heightPositive proper pieces) :
    (attempts.joins positive budget ordered height heightPositive proper chain).length + 1 = pieces.length := by
  induction chain with
  | single _ _ =>
    cases attempts with
    | cons _ _ _ rest => cases rest; rfl
  | cons _ _ _ _ rest ih =>
    cases attempts with
    | cons _ _ _ tail =>
      cases tail with
      | cons hermitian mesh prepared remaining =>
        change Nat.succ ((PathMeshAttempts.joins positive budget ordered height heightPositive proper rest
          (.cons hermitian mesh prepared remaining)).length + 1) = Nat.succ _
        exact congrArg Nat.succ (ih _)

/-- All resolved original cell counts on a checked path have one common value.

The hypothesis requires each retained cell attempt to have returned a count;
unresolved cells remain present and do not satisfy it. The conclusion follows
from each mesh's local comparisons and the original matrix joins.
-/
theorem PathMeshAttempts.counts_uniform {pieces : List (RawPiece n)} (chain : Chain pieces)
    (attempts : PathMeshAttempts positive budget ordered height heightPositive proper pieces)
    (resolved : ∀ row ∈ attempts.counts positive budget ordered height heightPositive proper,
      ∀ reading ∈ row, ∃ a b, reading = some (a, b)) :
    ∃ value, ∀ row ∈ attempts.counts positive budget ordered height heightPositive proper,
      ∀ reading ∈ row, reading = some (value, value) := by
  induction chain with
  | single _ _ =>
    cases attempts with
    | cons _ _ prepared rest =>
      cases rest
      have localResolved : ∀ reading ∈ prepared.counts positive budget ordered height heightPositive proper,
          ∃ a b, reading = some (a, b) := fun reading member => resolved _ (List.Mem.head _) reading member
      obtain ⟨value, uniform⟩ := prepared.counts_uniform positive budget ordered height heightPositive proper
        localResolved
      refine ⟨value, ?_⟩
      intro row member reading readingMember
      cases member with
      | head => exact uniform reading readingMember
      | tail _ impossible => cases impossible
  | cons _ _ bounds entries rest ih =>
    cases attempts with
    | cons firstHermitian firstMesh firstPrepared tail =>
      cases tail with
      | cons nextHermitian nextMesh nextPrepared remaining =>
        let tailAttempts := PathMeshAttempts.cons nextHermitian nextMesh nextPrepared remaining
        have tailResolved : ∀ row ∈ tailAttempts.counts positive budget ordered height heightPositive proper,
            ∀ reading ∈ row, ∃ a b, reading = some (a, b) :=
          fun row member reading readingMember => resolved row (List.Mem.tail _ member) reading readingMember
        obtain ⟨value, tailUniform⟩ := ih tailAttempts tailResolved
        have firstResolved : ∀ reading ∈ firstPrepared.counts positive budget ordered height heightPositive proper,
            ∃ a b, reading = some (a, b) := fun reading member => resolved _ (List.Mem.head _) reading member
        obtain ⟨firstValue, firstUniform⟩ := firstPrepared.counts_uniform positive budget ordered height
          heightPositive proper firstResolved
        have firstEnd := firstUniform _
          (firstPrepared.last_count_mem positive budget ordered height heightPositive proper)
        have nextStart := tailUniform _ (List.Mem.head _) _
          (nextPrepared.head_count_mem positive budget ordered height heightPositive proper)
        have transported := counts_transport_across_piece_join positive budget ordered height heightPositive proper
          (firstPrepared.last positive budget ordered height heightPositive proper)
          (nextPrepared.head positive budget ordered height heightPositive proper)
          firstMesh.last_upper nextMesh.head_lower entries firstValue firstValue value value firstEnd nextStart
        cases transported.2.1
        refine ⟨value, ?_⟩
        intro row member reading readingMember
        cases member with
        | head => exact firstUniform reading readingMember
        | tail _ member => exact tailUniform row member reading readingMember

end Purelib.LinearAlgebra.SpectralFlow.Clusters

end
