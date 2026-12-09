module

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.RootIsolation.Power.Frame.Move.Linear
import Purelib.RootIsolation.Power.Frame.Preparation.Circuit
import Purelib.Data.Vector.Dependent

/-! Cached directed local moves on the same retained reciprocal homotopy fibres. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_eq_mul_pow quarterRadius_nonneg quarterRadius_le_scale)
open Purelib.Data.Gaussian.Power.Bounds
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid (AmbientFrame)
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame
open Purelib.Riemann.Branches
open Purelib.Topology.Surface.Sewing

variable {chosenDepth : Nat} {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

namespace Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences

variable {assembly : Incidence meshes} {neighbors : faces.NeighborBank} {sides : sewing.Sides neighbors}
  {prepared : assembly.BoundaryPreparation sides} {frame : AmbientFrame bank.grid}
  {walk : Walks.Walk bank.grid
    (Gaussian.Components.Basic.point bank.ambient.xLower bank.ambient.yLower)
    (Gaussian.Components.Basic.point bank.ambient.xLower bank.ambient.yLower)}
  {saved : prepared.FrameSources frame walk}

namespace ReciprocalChordSampling.HomotopyPayment

open ClearSheetContinuation (Subdivision)

variable {occurrences : saved.SourceOccurrences} {source : Fin saved.positions.length}
  {lower upper : Fraction.Rational} {initial : Nat}
  {sampling : ReciprocalChordSampling occurrences source lower upper initial}
  {parameterDegree : Nat.Positive.RootDegree}

namespace FibreGrid

variable {gridLower gridUpper : Fraction.Rational}
  {gridBudget : Preparation.Budget gridLower gridUpper parameterDegree} {depth : Nat}
  {parameterAt : Subdivision.Endpoint → Subdivision.Endpoint → Canonical}
  {firstColumn : Column gridBudget depth
    (fun mix => parameterAt ⟨0, ⟨Fraction.Order.Basic.le_refl _, zero_le_one⟩⟩ mix)}
  {lastColumn : Column gridBudget depth
    (fun mix => parameterAt ⟨1, ⟨zero_le_one, Fraction.Order.Basic.le_refl _⟩⟩ mix)}

open Preparation.Budget (FibreAt)

/-- Both actual directions of local transport between the same two retained prepared fibres. -/
@[expose] def MovePair {a b : Canonical}
    (startFibre : PointFibre gridBudget a) (finishFibre : PointFibre gridBudget b) : Type 1 :=
  Move (FibreAt.frame (PointFibre.fibre startFibre)) (FibreAt.frame (PointFibre.fibre finishFibre)) ×
    Move (FibreAt.frame (PointFibre.fibre finishFibre)) (FibreAt.frame (PointFibre.fibre startFibre))

/-- Prepare each direction once on the actual supplied fibres and their same common boundary margin.

Both displayed displacements pay the original source fibre's retained
clearance. The constructors keep the supplied frames, roots and label
order; each direction retains its actual continued tracks and selections.
-/
private def prepareMovePair {a b : Canonical}
    (startFibre : PointFibre gridBudget a) (finishFibre : PointFibre gridBudget b)
    (forwardSmall : normSq (a - b) < gridBudget.bound)
    (backwardSmall : normSq (b - a) < gridBudget.bound) : MovePair startFibre finishFibre := by
  let sourcePoint := PointFibre.point startFibre
  let targetPoint := PointFibre.point finishFibre
  have forwardRead := congrArg₂ (fun x y : Canonical => normSq (x - y))
    (PointFibre.point_eq startFibre) (PointFibre.point_eq finishFibre)
  have backwardRead := congrArg₂ (fun x y : Canonical => normSq (x - y))
    (PointFibre.point_eq finishFibre) (PointFibre.point_eq startFibre)
  let forward := Move.ofPositiveFrames (source := sourcePoint) (target := targetPoint)
    (degree := parameterDegree)
    (FibreAt.frame (PointFibre.fibre startFibre)) (FibreAt.frame (PointFibre.fibre finishFibre))
    (FibreAt.separated (PointFibre.fibre startFibre))
      (fun index => (forwardRead.trans_lt forwardSmall).trans_eq
        (FibreAt.bound (PointFibre.fibre startFibre) index).symm)
  let backward := Move.ofPositiveFrames (source := targetPoint) (target := sourcePoint)
    (degree := parameterDegree)
    (FibreAt.frame (PointFibre.fibre finishFibre)) (FibreAt.frame (PointFibre.fibre startFibre))
    (FibreAt.separated (PointFibre.fibre finishFibre))
      (fun index => (backwardRead.trans_lt backwardSmall).trans_eq
        (FibreAt.bound (PointFibre.fibre finishFibre) index).symm)
  exact ⟨forward, backward⟩

/-- The actual original dyadic edge word retained for the two-clock grid. -/
@[expose] def ClockEdges (depth : Nat) : Type :=
  {parts : List Subdivision.ParameterEdge // parts = Subdivision.dyadicEdges depth
    ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩}

/-- The original word position at the left endpoint of a retained edge occurrence. -/
@[expose] def leftPosition (word : ClockWord depth) (parts : ClockEdges depth)
    (index : Fin parts.val.length) : Fin word.val.length :=
  word.leftIndex (Fin.cast (congrArg List.length parts.property) index)

/-- The original word position at the right endpoint of the same retained edge occurrence. -/
@[expose] def rightPosition (word : ClockWord depth) (parts : ClockEdges depth)
    (index : Fin parts.val.length) : Fin word.val.length :=
  word.rightIndex (Fin.cast (congrArg List.length parts.property) index)

/-- The left word position reads the same retained edge's actual endpoint. -/
theorem get_leftPosition (word : ClockWord depth) (parts : ClockEdges depth)
    (index : Fin parts.val.length) :
    word.get (leftPosition word parts index) = (parts.val[index.val]'index.isLt).left := by
  have selected : (parts.val[index.val]'index.isLt) =
      ((Subdivision.dyadicEdges depth
        ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)[index.val]'
          ((Fin.cast (congrArg List.length parts.property) index).isLt)) :=
    getElem_congr parts.property rfl index.isLt
  exact (word.get_leftIndex (Fin.cast (congrArg List.length parts.property) index)).trans
    (congrArg Subdivision.ParameterEdge.left selected).symm

/-- The right word position reads the same retained edge's actual endpoint. -/
theorem get_rightPosition (word : ClockWord depth) (parts : ClockEdges depth)
    (index : Fin parts.val.length) :
    word.get (rightPosition word parts index) = (parts.val[index.val]'index.isLt).right := by
  have selected : (parts.val[index.val]'index.isLt) =
      ((Subdivision.dyadicEdges depth
        ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)[index.val]'
          ((Fin.cast (congrArg List.length parts.property) index).isLt)) :=
    getElem_congr parts.property rfl index.isLt
  exact (word.get_rightIndex (Fin.cast (congrArg List.length parts.property) index)).trans
    (congrArg Subdivision.ParameterEdge.right selected).symm

/-- An edge-cache read is an actual occurrence of the original dyadic word. -/
private theorem part_member (parts : ClockEdges depth)
    (index : Fin parts.val.length) :
    parts.val[index.val]'index.isLt ∈ Subdivision.dyadicEdges depth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩ :=
  Eq.mp (congrArg (fun values : List Subdivision.ParameterEdge =>
    parts.val[index.val]'index.isLt ∈ values) parts.property) (List.getElem_mem index.isLt)

/-- Every stored clock vertex lies in an actual incident original dyadic clock interval.

The original word position supplies a bounded incident edge. Its exact
endpoint readback and original interval order give both scalar bounds,
including the first and final retained positions.
-/
theorem clock_interval (word : ClockWord depth) (point : Fin word.val.length) :
    ∃ part ∈ Subdivision.dyadicEdges depth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩,
      part.left.parameter ≤ (word.get point).parameter ∧
        (word.get point).parameter ≤ part.right.parameter := by
  rcases word.incident_edge point with ⟨index, atLeft | atRight⟩
  · let part := (Subdivision.dyadicEdges depth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)[index.val]'index.isLt
    have member := List.getElem_mem index.isLt
    have ordered := (Subdivision.dyadicEdges_between depth
      (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ⟨1, by constructor <;> decide⟩
      (by decide) member).2.1
    have read := congrArg Subdivision.Endpoint.parameter
      ((congrArg word.get atLeft).trans (word.get_leftIndex index))
    exact ⟨part, member, Eq.mpr (congrArg (fun value : Fraction.Rational =>
      part.left.parameter ≤ value ∧ value ≤ part.right.parameter) read) ⟨Fraction.Order.Basic.le_refl _, ordered⟩⟩
  · let part := (Subdivision.dyadicEdges depth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)[index.val]'index.isLt
    have member := List.getElem_mem index.isLt
    have ordered := (Subdivision.dyadicEdges_between depth
      (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ⟨1, by constructor <;> decide⟩
      (by decide) member).2.1
    have read := congrArg Subdivision.Endpoint.parameter
      ((congrArg word.get atRight).trans (word.get_rightIndex index))
    exact ⟨part, member, Eq.mpr (congrArg (fun value : Fraction.Rational =>
      part.left.parameter ≤ value ∧ value ≤ part.right.parameter) read) ⟨ordered, Fraction.Order.Basic.le_refl _⟩⟩

/-- The same scalar budget pays every ordered pair of retained clock points in one original finite cell. -/
@[expose] def CellSmall (budget : Preparation.Budget gridLower gridUpper parameterDegree) (depth : Nat)
    (parameterAt : Subdivision.Endpoint → Subdivision.Endpoint → Canonical) : Prop :=
  ∀ timeEdge mixEdge : Subdivision.ParameterEdge,
    timeEdge ∈ Subdivision.dyadicEdges depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩ →
    mixEdge ∈ Subdivision.dyadicEdges depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩ →
    ∀ time otherTime mix otherMix : Subdivision.Endpoint,
      timeEdge.left.parameter ≤ time.parameter ∧ time.parameter ≤ timeEdge.right.parameter →
      timeEdge.left.parameter ≤ otherTime.parameter ∧ otherTime.parameter ≤ timeEdge.right.parameter →
      mixEdge.left.parameter ≤ mix.parameter ∧ mix.parameter ≤ mixEdge.right.parameter →
      mixEdge.left.parameter ≤ otherMix.parameter ∧ otherMix.parameter ≤ mixEdge.right.parameter →
      normSq (parameterAt time mix - parameterAt otherTime otherMix) < budget.bound

/-- One paid original cell bounds both directions of its horizontal side at a retained row.

The row clock belongs to an actual incident interval. The retained edge
supplies the two spatial endpoints; the original two-clock payment bounds
both directed displacements inside that same cell.
-/
private theorem horizontal_small (word : ClockWord depth)
    (paid : CellSmall gridBudget depth parameterAt)
    (parts : ClockEdges depth) (mix : Fin word.val.length) (index : Fin parts.val.length) :
    let a := parameterAt
      (word.get (leftPosition word parts index)) (word.get mix)
    let b := parameterAt
      (word.get (rightPosition word parts index)) (word.get mix)
    normSq (a - b) < gridBudget.bound ∧ normSq (b - a) < gridBudget.bound := by
  let part := parts.val[index.val]'index.isLt
  have member := part_member parts index
  have ordered := (Subdivision.dyadicEdges_between depth
    (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ⟨1, by constructor <;> decide⟩
    (by decide) member).2.1
  have fromRead := congrArg Subdivision.Endpoint.parameter (get_leftPosition word parts index)
  have toRead := congrArg Subdivision.Endpoint.parameter (get_rightPosition word parts index)
  have fromInside := Eq.mpr (congrArg (fun value : Fraction.Rational =>
    part.left.parameter ≤ value ∧ value ≤ part.right.parameter) fromRead)
      ⟨Fraction.Order.Basic.le_refl _, ordered⟩
  have toInside := Eq.mpr (congrArg (fun value : Fraction.Rational =>
    part.left.parameter ≤ value ∧ value ≤ part.right.parameter) toRead)
      ⟨ordered, Fraction.Order.Basic.le_refl _⟩
  rcases clock_interval word mix with ⟨mixPart, mixMember, mixInside⟩
  exact ⟨paid part mixPart member mixMember
    (word.get (leftPosition word parts index)) (word.get (rightPosition word parts index))
    (word.get mix) (word.get mix) fromInside toInside mixInside mixInside,
    paid part mixPart member mixMember
      (word.get (rightPosition word parts index)) (word.get (leftPosition word parts index))
      (word.get mix) (word.get mix) toInside fromInside mixInside mixInside⟩

/-- One paid original cell bounds both directions of its vertical side at a retained column.

The column clock belongs to an actual incident interval. The retained edge
supplies the two homotopy endpoints; the original two-clock payment bounds
both directed displacements inside that same cell.
-/
private theorem vertical_small (word : ClockWord depth)
    (paid : CellSmall gridBudget depth parameterAt)
    (parts : ClockEdges depth) (index : Fin parts.val.length) (time : Fin word.val.length) :
    let a := parameterAt (word.get time)
      (word.get (leftPosition word parts index))
    let b := parameterAt (word.get time)
      (word.get (rightPosition word parts index))
    normSq (a - b) < gridBudget.bound ∧ normSq (b - a) < gridBudget.bound := by
  let part := parts.val[index.val]'index.isLt
  have member := part_member parts index
  have ordered := (Subdivision.dyadicEdges_between depth
    (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ⟨1, by constructor <;> decide⟩
    (by decide) member).2.1
  have fromRead := congrArg Subdivision.Endpoint.parameter (get_leftPosition word parts index)
  have toRead := congrArg Subdivision.Endpoint.parameter (get_rightPosition word parts index)
  have fromInside := Eq.mpr (congrArg (fun value : Fraction.Rational =>
    part.left.parameter ≤ value ∧ value ≤ part.right.parameter) fromRead)
      ⟨Fraction.Order.Basic.le_refl _, ordered⟩
  have toInside := Eq.mpr (congrArg (fun value : Fraction.Rational =>
    part.left.parameter ≤ value ∧ value ≤ part.right.parameter) toRead)
      ⟨ordered, Fraction.Order.Basic.le_refl _⟩
  rcases clock_interval word time with ⟨timePart, timeMember, timeInside⟩
  exact ⟨paid timePart part timeMember member
    (word.get time) (word.get time)
    (word.get (leftPosition word parts index)) (word.get (rightPosition word parts index))
    timeInside timeInside fromInside toInside,
    paid timePart part timeMember member
      (word.get time) (word.get time)
      (word.get (rightPosition word parts index)) (word.get (leftPosition word parts index))
      timeInside timeInside toInside fromInside⟩

set_option genInjectivity false in
/-- Actual horizontal and vertical local moves on one retained original two-clock fibre bank.

The original fibre grid and dyadic edge word remain data values. Both
directions of every edge are stored once and use those same two cached
endpoint fibres; no point lookup, frame rebuilding or fallback is present.
-/
structure Moves (grid : FibreGrid gridBudget depth parameterAt firstColumn lastColumn) : Type 3 where
  /-- The retained original fibre grid with its literal identity. -/
  originalData : {value : FibreGrid gridBudget depth parameterAt firstColumn lastColumn // value = grid}
  /-- The retained original dyadic edge word. -/
  parts : ClockEdges depth
  /-- The retained horizontal move pairs across all rows and dyadic edges. -/
  horizontalBank : DependentVector fun mix : Fin originalData.val.word.val.length =>
    DependentVector fun index : Fin parts.val.length =>
      MovePair (originalData.val.get mix (leftPosition originalData.val.word parts index))
        (originalData.val.get mix (rightPosition originalData.val.word parts index))
  /-- The retained vertical move pairs across all dyadic edges and columns. -/
  verticalBank : DependentVector fun index : Fin parts.val.length =>
    DependentVector fun time : Fin originalData.val.word.val.length =>
      MovePair (originalData.val.get (leftPosition originalData.val.word parts index) time)
        (originalData.val.get (rightPosition originalData.val.word parts index) time)

namespace MovePair

/-- Retag the same two directed moves using the complete retained endpoint-fibre readbacks.

The displayed scalar equalities and whole fibre equalities identify the
original frames. Equality elimination retains both actual Move values,
including their complete forward and inverse classification data.
-/
private def atValues {a b c d : Canonical}
    (first : PointFibre gridBudget a) (last : PointFibre gridBudget b)
    (otherFirst : PointFibre gridBudget c) (otherLast : PointFibre gridBudget d)
    (firstRead : c = a) (lastRead : d = b)
    (first_eq : Eq.mp (congrArg (fun point => PointFibre gridBudget point) firstRead) otherFirst = first)
    (last_eq : Eq.mp (congrArg (fun point => PointFibre gridBudget point) lastRead) otherLast = last)
    (moves : MovePair first last) :
    {value : MovePair otherFirst otherLast //
      value.1.matching = moves.1.matching ∧ value.2.matching = moves.2.matching} := by
  cases firstRead
  cases lastRead
  cases first_eq
  cases last_eq
  exact ⟨moves, rfl, rfl⟩

end MovePair

/-- The original directed edge occurrences of one complete retained boundary column.

This is the existing DependentVector of original MovePairs. Its endpoints
are whole column entries at the actual original clock-word positions.
-/
@[expose] def ColumnMoves (word : ClockWord depth) (parts : ClockEdges depth)
    (parameterAt : Subdivision.Endpoint → Canonical) (column : Column gridBudget depth parameterAt) : Type 2 :=
  DependentVector fun index : Fin parts.val.length =>
    MovePair (column word (leftPosition word parts index))
      (column word (rightPosition word parts index))

/-- Build a complete column's two directed moves once from the supplied original endpoint fibres.

Each original ordered edge retains both endpoint fibres and pays both
directions below the same budget margin. Only the original positive Move
constructors run; no root frame or prepared fibre is constructed here.
-/
def prepareColumnMoves (word : ClockWord depth) (parts : ClockEdges depth)
    (parameterAt : Subdivision.Endpoint → Canonical) (column : Column gridBudget depth parameterAt)
    (small : ∀ index,
      let a := parameterAt (word.get (leftPosition word parts index))
      let b := parameterAt (word.get (rightPosition word parts index))
      normSq (a - b) < gridBudget.bound ∧ normSq (b - a) < gridBudget.bound) :
    ColumnMoves word parts parameterAt column :=
  DependentVector.ofFn fun index =>
    let startFibre := column word (leftPosition word parts index)
    let finishFibre := column word (rightPosition word parts index)
    let paid := small index
    prepareMovePair startFibre finishFibre paid.1 paid.2

/-- Prepare one retained column's moves using the same grid's cell payment.

The displayed column clock is read from an original bounded word position.
Both directed moves use the supplied complete column entries at the same
retained edge positions, without constructing a replacement column.
-/
def prepareColumnMovesOfCell (word : ClockWord depth) (parts : ClockEdges depth)
    (parameterAt : Subdivision.Endpoint → Subdivision.Endpoint → Canonical)
    (paid : CellSmall gridBudget depth parameterAt) (position : Fin word.val.length)
    (clock : Subdivision.Endpoint) (clockRead : word.get position = clock)
    (column : Column gridBudget depth (fun mix => parameterAt clock mix)) :
    ColumnMoves word parts (fun mix => parameterAt clock mix) column := by
  have small (index : Fin parts.val.length) :
      let a := parameterAt clock (word.get (leftPosition word parts index))
      let b := parameterAt clock (word.get (rightPosition word parts index))
      normSq (a - b) < gridBudget.bound ∧ normSq (b - a) < gridBudget.bound := by
    have original := vertical_small word paid parts index position
    exact Eq.mp (congrArg (fun time : Subdivision.Endpoint =>
      normSq (parameterAt time (word.get (leftPosition word parts index)) -
        parameterAt time (word.get (rightPosition word parts index))) < gridBudget.bound ∧
      normSq (parameterAt time (word.get (rightPosition word parts index)) -
        parameterAt time (word.get (leftPosition word parts index))) < gridBudget.bound) clockRead) original
  exact prepareColumnMoves word parts _ column small

namespace ColumnMoves

/-- Retag the same cached column moves through whole original-fibre transports at every endpoint.

Only an existing bounded vector is traversed. Both directed Move values
are retained through equality elimination, and both complete matching
readbacks are supplied at their original edge positions.
-/
def atParameters (word : ClockWord depth) (parts : ClockEdges depth)
    (parameterAt other : Subdivision.Endpoint → Canonical) (column : Column gridBudget depth parameterAt)
    (same : ∀ mix, parameterAt mix = other mix) (moves : ColumnMoves word parts parameterAt column) :
    {value : ColumnMoves word parts other (Column.atParameters column other same) // ∀ index,
      (value.get index).1.matching = (moves.get index).1.matching ∧
      (value.get index).2.matching = (moves.get index).2.matching} := by
  let entry := fun index : Fin parts.val.length =>
    MovePair.atValues
      (column word (leftPosition word parts index)) (column word (rightPosition word parts index))
      (Column.atParameters column other same word (leftPosition word parts index))
      (Column.atParameters column other same word (rightPosition word parts index))
      (same (word.get (leftPosition word parts index))).symm
      (same (word.get (rightPosition word parts index))).symm
      (Column.atParameters_eq column other same word (leftPosition word parts index))
      (Column.atParameters_eq column other same word (rightPosition word parts index)) (moves.get index)
  let values := DependentVector.ofFn fun index => (entry index).val
  refine ⟨values, ?_⟩
  intro index
  have read := DependentVector.ofFn_get (fun position => (entry position).val) index
  exact ⟨(congrArg (fun pair => pair.1.matching) read).trans (entry index).property.1,
    (congrArg (fun pair => pair.2.matching) read).trans (entry index).property.2⟩

/-- Retag the complete original column-move cache along equality of its retained clock-word value. -/
def atWord {word other : ClockWord depth} (same : word = other) (parts : ClockEdges depth)
    (parameterAt : Subdivision.Endpoint → Canonical) (column : Column gridBudget depth parameterAt)
    (moves : ColumnMoves word parts parameterAt column) : ColumnMoves other parts parameterAt column := by
  cases same
  exact moves

/-- Clock retagging preserves all original directed Move values as one complete retained vector. -/
theorem atWord_data {word other : ClockWord depth} (same : word = other) (parts : ClockEdges depth)
    (parameterAt : Subdivision.Endpoint → Canonical) (column : Column gridBudget depth parameterAt)
    (moves : ColumnMoves word parts parameterAt column) :
    HEq (atWord same parts parameterAt column moves) moves := by
  cases same
  rfl

end ColumnMoves

/-- Reuse a supplied original boundary pair, or prepare only one actual interior-column pair. -/
private def prepareColumnEntry (grid : FibreGrid gridBudget depth parameterAt firstColumn lastColumn)
    (parts : ClockEdges depth)
    (firstMoves : ColumnMoves grid.word parts
      (fun mix => parameterAt ⟨0, by constructor <;> decide⟩ mix) firstColumn)
    (lastMoves : ColumnMoves grid.word parts
      (fun mix => parameterAt ⟨1, by constructor <;> decide⟩ mix) lastColumn)
    (cellSmall : CellSmall gridBudget depth parameterAt)
    (index : Fin parts.val.length) (time : Fin grid.word.val.length) :
    MovePair (grid.get (leftPosition grid.word parts index) time)
      (grid.get (rightPosition grid.word parts index) time) := by
  if atFirst : time = grid.word.first then
    cases atFirst
    exact (MovePair.atValues
      (firstColumn grid.word (leftPosition grid.word parts index))
      (firstColumn grid.word (rightPosition grid.word parts index))
      (grid.get (leftPosition grid.word parts index) grid.word.first)
      (grid.get (rightPosition grid.word parts index) grid.word.first)
      (grid.left_point _) (grid.left_point _) (grid.left_eq _) (grid.left_eq _)
      (firstMoves.get index)).val
  else if atLast : time = grid.word.last then
    cases atLast
    exact (MovePair.atValues
      (lastColumn grid.word (leftPosition grid.word parts index))
      (lastColumn grid.word (rightPosition grid.word parts index))
      (grid.get (leftPosition grid.word parts index) grid.word.last)
      (grid.get (rightPosition grid.word parts index) grid.word.last)
      (grid.right_point _) (grid.right_point _) (grid.right_eq _) (grid.right_eq _)
      (lastMoves.get index)).val
  else
    let startFibre := grid.get (leftPosition grid.word parts index) time
    let finishFibre := grid.get (rightPosition grid.word parts index) time
    let paid := vertical_small grid.word cellSmall parts index time
    exact prepareMovePair startFibre finishFibre paid.1 paid.2

/-- The first boundary branch retains both complete supplied directed matching values. -/
private theorem prepareColumnEntry_first_matching
    (grid : FibreGrid gridBudget depth parameterAt firstColumn lastColumn)
    (parts : ClockEdges depth)
    (firstMoves : ColumnMoves grid.word parts
      (fun mix => parameterAt ⟨0, by constructor <;> decide⟩ mix) firstColumn)
    (lastMoves : ColumnMoves grid.word parts
      (fun mix => parameterAt ⟨1, by constructor <;> decide⟩ mix) lastColumn)
    (cellSmall : CellSmall gridBudget depth parameterAt)
    (index : Fin parts.val.length) :
    (prepareColumnEntry grid parts firstMoves lastMoves cellSmall index grid.word.first).1.matching =
        (firstMoves.get index).1.matching ∧
      (prepareColumnEntry grid parts firstMoves lastMoves cellSmall index grid.word.first).2.matching =
        (firstMoves.get index).2.matching := by
  unfold prepareColumnEntry
  rewrite [dite_eq_left rfl]
  exact (MovePair.atValues
      (firstColumn grid.word (leftPosition grid.word parts index))
      (firstColumn grid.word (rightPosition grid.word parts index))
      (grid.get (leftPosition grid.word parts index) grid.word.first)
      (grid.get (rightPosition grid.word parts index) grid.word.first)
      (grid.left_point _) (grid.left_point _) (grid.left_eq _) (grid.left_eq _)
      (firstMoves.get index)).property

/-- The last boundary branch retains both complete supplied directed matching values. -/
private theorem prepareColumnEntry_last_matching
    (grid : FibreGrid gridBudget depth parameterAt firstColumn lastColumn)
    (parts : ClockEdges depth)
    (firstMoves : ColumnMoves grid.word parts
      (fun mix => parameterAt ⟨0, by constructor <;> decide⟩ mix) firstColumn)
    (lastMoves : ColumnMoves grid.word parts
      (fun mix => parameterAt ⟨1, by constructor <;> decide⟩ mix) lastColumn)
    (cellSmall : CellSmall gridBudget depth parameterAt)
    (index : Fin parts.val.length) :
    (prepareColumnEntry grid parts firstMoves lastMoves cellSmall index grid.word.last).1.matching =
        (lastMoves.get index).1.matching ∧
      (prepareColumnEntry grid parts firstMoves lastMoves cellSmall index grid.word.last).2.matching =
        (lastMoves.get index).2.matching := by
  have notFirst : grid.word.last ≠ grid.word.first := fun same =>
    grid.word.first_ne_last (by
      intro endpoints
      exact (show (0 : Fraction.Rational) ≠ 1 by decide)
        (congrArg Subdivision.Endpoint.parameter endpoints)) same.symm
  unfold prepareColumnEntry
  rewrite [dite_eq_right notFirst, dite_eq_left rfl]
  exact (MovePair.atValues
      (lastColumn grid.word (leftPosition grid.word parts index))
      (lastColumn grid.word (rightPosition grid.word parts index))
      (grid.get (leftPosition grid.word parts index) grid.word.last)
      (grid.get (rightPosition grid.word parts index) grid.word.last)
      (grid.right_point _) (grid.right_point _) (grid.right_eq _) (grid.right_eq _)
      (lastMoves.get index)).property

/-- Prepare one grid's remaining moves while reusing both complete supplied boundary-move columns.

Horizontal pairs retain their original order. The vertical loop first
selects the original first column, then the original last column, and
prepares only an interior-column pair. Supplied boundary MovePairs are
transported through the grid's whole-fibre readbacks; none is rebuilt.
-/
def prepareWithColumns (grid : FibreGrid gridBudget depth parameterAt firstColumn lastColumn)
    (parts : ClockEdges depth)
    (firstMoves : ColumnMoves grid.word parts
      (fun mix => parameterAt ⟨0, by constructor <;> decide⟩ mix) firstColumn)
    (lastMoves : ColumnMoves grid.word parts
      (fun mix => parameterAt ⟨1, by constructor <;> decide⟩ mix) lastColumn)
    (cellSmall : CellSmall gridBudget depth parameterAt) : Moves grid := by
  let pointCount := grid.word.val.length
  let edgeCount := parts.val.length
  let horizontal := DependentVector.ofFn (size := pointCount) fun mix =>
    DependentVector.ofFn (size := edgeCount) fun index =>
      let startFibre := grid.get mix (leftPosition grid.word parts index)
      let finishFibre := grid.get mix (rightPosition grid.word parts index)
      let paid := horizontal_small grid.word cellSmall parts mix index
      prepareMovePair startFibre finishFibre paid.1 paid.2
  let vertical := DependentVector.ofFn (size := edgeCount) fun index =>
    DependentVector.ofFn (size := pointCount) (prepareColumnEntry grid parts firstMoves lastMoves cellSmall index)
  exact ⟨⟨grid, rfl⟩, parts, horizontal, vertical⟩

section ChordPreparation

variable {payment : HomotopyPayment sampling parameterDegree} {edge : Subdivision.ParameterEdge}
  {first : PointFibre payment.budget ((occurrences.get source).point edge.left.parameter)⁻¹}
  {last : PointFibre payment.budget ((occurrences.get source).point edge.right.parameter)⁻¹}

/-- Prepare each original directed side once from the same paid and retained endpoint fibres.

The original grid, edge word and both dimensions are bound before the
callbacks. Every helper is fully applied; each actual pair of cached
fibres is passed as data to the two original positive Move constructors.
-/
def prepareMoves (parameterDegree : Nat.Positive.RootDegree)
    (payment : HomotopyPayment sampling parameterDegree)
    (edge : Subdivision.ParameterEdge)
    (first : PointFibre payment.budget ((occurrences.get source).point edge.left.parameter)⁻¹)
    (last : PointFibre payment.budget ((occurrences.get source).point edge.right.parameter)⁻¹)
    (grid : FibreGrid.Fixed payment edge first last)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (baseMember : edge ∈ Subdivision.dyadicEdges payment.clocks.stage
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
     : Moves grid := by
  let parts : ClockEdges payment.clocks.stage := ⟨Subdivision.dyadicEdges payment.clocks.stage
    ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩, rfl⟩
  have cellSmall : CellSmall payment.budget payment.clocks.stage
      (fun time mix => (occurrences.get source).reciprocalChord edge time.parameter mix.parameter) :=
    payment.cell_small lower_eq upper_eq payment.clocks.stage edge baseMember
      payment.clocks.stage (Nat.le_refl _)
  let pointCount := grid.word.val.length
  let edgeCount := parts.val.length
  let horizontal := DependentVector.ofFn (size := pointCount) fun mix =>
    DependentVector.ofFn (size := edgeCount) fun index =>
      let startFibre := grid.get mix (leftPosition grid.word parts index)
      let finishFibre := grid.get mix (rightPosition grid.word parts index)
      let paid := horizontal_small grid.word cellSmall parts mix index
      prepareMovePair (parameterDegree := parameterDegree) startFibre finishFibre paid.1 paid.2
  let vertical := DependentVector.ofFn (size := edgeCount) fun index =>
    DependentVector.ofFn (size := pointCount) fun time =>
      let startFibre := grid.get (leftPosition grid.word parts index) time
      let finishFibre := grid.get (rightPosition grid.word parts index) time
      let paid := vertical_small grid.word cellSmall parts index time
      prepareMovePair (parameterDegree := parameterDegree) startFibre finishFibre paid.1 paid.2
  exact ⟨⟨grid, rfl⟩, parts, horizontal, vertical⟩

end ChordPreparation

namespace Moves

variable {grid : FibreGrid gridBudget depth parameterAt firstColumn lastColumn}

/-- Read the actual original fibre-grid value retained before every move callback. -/
@[expose] def original (moves : Moves grid) : FibreGrid gridBudget depth parameterAt firstColumn lastColumn :=
  moves.originalData.val

/-- The retained grid is the exact supplied parent with its original fibres and labels. -/
theorem original_eq (moves : Moves grid) : moves.original = grid := moves.originalData.property

/-- Read both cached actual horizontal directions at one bounded row and original edge occurrence. -/
@[expose] def horizontal (moves : Moves grid) (mix : Fin moves.original.word.val.length)
    (index : Fin moves.parts.val.length) :
    MovePair (moves.original.get mix (leftPosition moves.original.word moves.parts index))
      (moves.original.get mix (rightPosition moves.original.word moves.parts index)) :=
  (moves.horizontalBank.get mix).get index

/-- Read both cached actual vertical directions at one original edge occurrence and bounded column. -/
@[expose] def vertical (moves : Moves grid) (index : Fin moves.parts.val.length)
    (time : Fin moves.original.word.val.length) :
    MovePair (moves.original.get (leftPosition moves.original.word moves.parts index) time)
      (moves.original.get (rightPosition moves.original.word moves.parts index) time) :=
  (moves.verticalBank.get index).get time

/-- The two positive routes around an actual cell use the same cached fibres and original target label.

The four actual cached corners and reverse top/left moves give the original
four-move return law. Two-move return cancels those reverse sides on the
same retained fibres, preserving the order of the positive transports.
-/
theorem cell_commute (moves : Moves grid)
    (timeEdge mixEdge : Fin moves.parts.val.length) (label : Fin parameterDegree.value) :
    ((moves.vertical mixEdge (rightPosition moves.original.word moves.parts timeEdge)).1).targetIndex
      (((moves.horizontal (leftPosition moves.original.word moves.parts mixEdge) timeEdge).1).targetIndex label) =
    ((moves.horizontal (rightPosition moves.original.word moves.parts mixEdge) timeEdge).1).targetIndex
      (((moves.vertical mixEdge (leftPosition moves.original.word moves.parts timeEdge)).1).targetIndex label) := by
  if atLeastTwo : 2 ≤ parameterDegree.value then
    let a := moves.original.get (leftPosition moves.original.word moves.parts mixEdge)
      (leftPosition moves.original.word moves.parts timeEdge)
    let b := moves.original.get (leftPosition moves.original.word moves.parts mixEdge)
      (rightPosition moves.original.word moves.parts timeEdge)
    let c := moves.original.get (rightPosition moves.original.word moves.parts mixEdge)
      (rightPosition moves.original.word moves.parts timeEdge)
    let d := moves.original.get (rightPosition moves.original.word moves.parts mixEdge)
      (leftPosition moves.original.word moves.parts timeEdge)
    let bottom := (moves.horizontal (leftPosition moves.original.word moves.parts mixEdge) timeEdge).1
    let right := (moves.vertical mixEdge (rightPosition moves.original.word moves.parts timeEdge)).1
    let top := (moves.horizontal (rightPosition moves.original.word moves.parts mixEdge) timeEdge).1
    let left := (moves.vertical mixEdge (leftPosition moves.original.word moves.parts timeEdge)).1
    let reverseTop := (moves.horizontal (rightPosition moves.original.word moves.parts mixEdge) timeEdge).2
    let reverseLeft := (moves.vertical mixEdge (leftPosition moves.original.word moves.parts timeEdge)).2
    let target := right.targetIndex (bottom.targetIndex label)
    have circuit := FibreAt.four_move_return (PointFibre.fibre a) (PointFibre.fibre b)
      (PointFibre.fibre c) (PointFibre.fibre d) bottom right reverseTop reverseLeft label
    have sourceReturn := FibreAt.two_move_return (PointFibre.fibre a) (PointFibre.fibre d)
      atLeastTwo left reverseLeft label
    have through := reverseLeft.targetIndex_injective (circuit.trans sourceReturn.symm)
    have targetReturn := FibreAt.two_move_return (PointFibre.fibre c) (PointFibre.fibre d)
      atLeastTwo reverseTop top target
    exact targetReturn.symm.trans (congrArg top.targetIndex through)
  else
    have atMostOne : parameterDegree.value ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge atLeastTwo)
    apply Fin.ext
    apply Nat.le_antisymm
    · exact (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Fin.isLt _) atMostOne)).trans (Nat.zero_le _)
    · exact (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Fin.isLt _) atMostOne)).trans (Nat.zero_le _)

/-- Scalar point transports and complete retained-fibre identities make an actual local move stationary.

Both endpoints transport to the same supplied fibre. These actual data
identities identify their prepared frames before the original stationary
local-move law is applied.
-/
private theorem stationary_of_points
    {a b point : Canonical} (startFibre : PointFibre gridBudget a) (finishFibre : PointFibre gridBudget b)
    (value : PointFibre gridBudget point) (aRead : a = point) (bRead : b = point)
    (start_eq : Eq.mp (congrArg (fun parameter : Canonical => PointFibre gridBudget parameter) aRead)
      startFibre = value)
    (finish_eq : Eq.mp (congrArg (fun parameter : Canonical => PointFibre gridBudget parameter) bRead)
      finishFibre = value)
    (move : Move (FibreAt.frame (PointFibre.fibre startFibre)) (FibreAt.frame (PointFibre.fibre finishFibre)))
    (label : Fin parameterDegree.value) :
    move.targetIndex label = label := by
  if atLeastTwo : 2 ≤ parameterDegree.value then
    cases aRead
    cases bRead
    cases start_eq
    cases finish_eq
    exact Move.stationary_targetIndex atLeastTwo move label
  else
    have atMostOne : parameterDegree.value ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge atLeastTwo)
    apply Fin.ext
    apply Nat.le_antisymm
    · exact (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Fin.isLt _) atMostOne)).trans (Nat.zero_le _)
    · exact (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Fin.isLt _) atMostOne)).trans (Nat.zero_le _)

section FixedColumns

variable {payment : HomotopyPayment sampling parameterDegree} {edge : Subdivision.ParameterEdge}
  {first : PointFibre payment.budget ((occurrences.get source).point edge.left.parameter)⁻¹}
  {last : PointFibre payment.budget ((occurrences.get source).point edge.right.parameter)⁻¹}

variable {fixedGrid : FibreGrid.Fixed payment edge first last}

/-- Every actual positive source-column move preserves the original source fibre's label.

The retained grid's source-point and complete fibre readbacks identify
both endpoints with its supplied original source owner. No coordinate-only
or heterogeneous-equality premise substitutes for those readbacks.
-/
theorem vertical_first (moves : Moves fixedGrid)
    (index : Fin moves.parts.val.length) (label : Fin parameterDegree.value) :
    ((moves.vertical index moves.original.word.first).1).targetIndex label = label :=
  stationary_of_points
    (moves.original.get (leftPosition moves.original.word moves.parts index) moves.original.word.first)
    (moves.original.get (rightPosition moves.original.word moves.parts index) moves.original.word.first) first
    (moves.original.first_point (payment := payment) (leftPosition moves.original.word moves.parts index))
    (moves.original.first_point (payment := payment) (rightPosition moves.original.word moves.parts index))
    (moves.original.first_eq (payment := payment) (leftPosition moves.original.word moves.parts index))
    (moves.original.first_eq (payment := payment) (rightPosition moves.original.word moves.parts index))
    (moves.vertical index moves.original.word.first).1 label

/-- Every actual positive target-column move preserves the original target fibre's label.

The retained grid's target-point and complete fibre readbacks identify
both endpoints with its supplied original target owner. The two original
endpoint owners remain distinct even when their radicands agree.
-/
theorem vertical_last (moves : Moves fixedGrid)
    (index : Fin moves.parts.val.length) (label : Fin parameterDegree.value) :
    ((moves.vertical index moves.original.word.last).1).targetIndex label = label :=
  stationary_of_points
    (moves.original.get (leftPosition moves.original.word moves.parts index) moves.original.word.last)
    (moves.original.get (rightPosition moves.original.word moves.parts index) moves.original.word.last) last
    (moves.original.last_point (payment := payment) (leftPosition moves.original.word moves.parts index))
    (moves.original.last_point (payment := payment) (rightPosition moves.original.word moves.parts index))
    (moves.original.last_eq (payment := payment) (leftPosition moves.original.word moves.parts index))
    (moves.original.last_eq (payment := payment) (rightPosition moves.original.word moves.parts index))
    (moves.vertical index moves.original.word.last).1 label

end FixedColumns

end Moves

/-- The actual boundary-cache constructor retains the identical supplied ordered edge word. -/
theorem prepareWithColumns_parts (grid : FibreGrid gridBudget depth parameterAt firstColumn lastColumn)
    (parts : ClockEdges depth)
    (firstMoves : ColumnMoves grid.word parts
      (fun mix => parameterAt ⟨0, by constructor <;> decide⟩ mix) firstColumn)
    (lastMoves : ColumnMoves grid.word parts
      (fun mix => parameterAt ⟨1, by constructor <;> decide⟩ mix) lastColumn)
    (cellSmall : CellSmall gridBudget depth parameterAt) :
    (prepareWithColumns grid parts firstMoves lastMoves cellSmall).parts = parts := by
  rfl

/-- The actual prepared first column uses both matching values of its same retained input cache. -/
theorem prepareWithColumns_first_matching (grid : FibreGrid gridBudget depth parameterAt firstColumn lastColumn)
    (parts : ClockEdges depth)
    (firstMoves : ColumnMoves grid.word parts
      (fun mix => parameterAt ⟨0, by constructor <;> decide⟩ mix) firstColumn)
    (lastMoves : ColumnMoves grid.word parts
      (fun mix => parameterAt ⟨1, by constructor <;> decide⟩ mix) lastColumn)
    (cellSmall : CellSmall gridBudget depth parameterAt)
    (index : Fin parts.val.length) :
    let moves := prepareWithColumns grid parts firstMoves lastMoves cellSmall
    let retainedIndex := Fin.cast (congrArg (fun value : ClockEdges depth => value.val.length)
      (prepareWithColumns_parts grid parts firstMoves lastMoves cellSmall)).symm index
    (moves.vertical retainedIndex moves.original.word.first).1.matching = (firstMoves.get index).1.matching ∧
      (moves.vertical retainedIndex moves.original.word.first).2.matching = (firstMoves.get index).2.matching := by
  have row := DependentVector.ofFn_get
    (fun edge : Fin parts.val.length => DependentVector.ofFn
      (prepareColumnEntry grid parts firstMoves lastMoves cellSmall edge)) index
  have entry := DependentVector.ofFn_get
    (prepareColumnEntry grid parts firstMoves lastMoves cellSmall index) grid.word.first
  have selected :
      (prepareWithColumns grid parts firstMoves lastMoves cellSmall).vertical
        (Fin.cast (congrArg (fun value : ClockEdges depth => value.val.length)
          (prepareWithColumns_parts grid parts firstMoves lastMoves cellSmall)).symm index)
        (prepareWithColumns grid parts firstMoves lastMoves cellSmall).original.word.first =
        prepareColumnEntry grid parts firstMoves lastMoves cellSmall index grid.word.first :=
    (congrArg (fun values => values.get grid.word.first) row).trans entry
  have original := prepareColumnEntry_first_matching grid parts firstMoves lastMoves cellSmall index
  exact ⟨(congrArg (fun pair => pair.1.matching) selected).trans original.1,
    (congrArg (fun pair => pair.2.matching) selected).trans original.2⟩

/-- The actual prepared last column uses both matching values of its same retained input cache. -/
theorem prepareWithColumns_last_matching (grid : FibreGrid gridBudget depth parameterAt firstColumn lastColumn)
    (parts : ClockEdges depth)
    (firstMoves : ColumnMoves grid.word parts
      (fun mix => parameterAt ⟨0, by constructor <;> decide⟩ mix) firstColumn)
    (lastMoves : ColumnMoves grid.word parts
      (fun mix => parameterAt ⟨1, by constructor <;> decide⟩ mix) lastColumn)
    (cellSmall : CellSmall gridBudget depth parameterAt)
    (index : Fin parts.val.length) :
    let moves := prepareWithColumns grid parts firstMoves lastMoves cellSmall
    let retainedIndex := Fin.cast (congrArg (fun value : ClockEdges depth => value.val.length)
      (prepareWithColumns_parts grid parts firstMoves lastMoves cellSmall)).symm index
    (moves.vertical retainedIndex moves.original.word.last).1.matching = (lastMoves.get index).1.matching ∧
      (moves.vertical retainedIndex moves.original.word.last).2.matching = (lastMoves.get index).2.matching := by
  have row := DependentVector.ofFn_get
    (fun edge : Fin parts.val.length => DependentVector.ofFn
      (prepareColumnEntry grid parts firstMoves lastMoves cellSmall edge)) index
  have entry := DependentVector.ofFn_get
    (prepareColumnEntry grid parts firstMoves lastMoves cellSmall index) grid.word.last
  have selected :
      (prepareWithColumns grid parts firstMoves lastMoves cellSmall).vertical
        (Fin.cast (congrArg (fun value : ClockEdges depth => value.val.length)
          (prepareWithColumns_parts grid parts firstMoves lastMoves cellSmall)).symm index)
        (prepareWithColumns grid parts firstMoves lastMoves cellSmall).original.word.last =
        prepareColumnEntry grid parts firstMoves lastMoves cellSmall index grid.word.last :=
    (congrArg (fun values => values.get grid.word.last) row).trans entry
  have original := prepareColumnEntry_last_matching grid parts firstMoves lastMoves cellSmall index
  exact ⟨(congrArg (fun pair => pair.1.matching) selected).trans original.1,
    (congrArg (fun pair => pair.2.matching) selected).trans original.2⟩

namespace ColumnMoves

/-- A directed boundary move is stationary when both whole endpoints are the same retained fibre.

The point equations only retag the supplied complete values. The original
stationary Move law is used at degree at least two; the actual degree-one
case retains its original unique bounded index.
-/
theorem edge_stationary (word : ClockWord depth) (parts : ClockEdges depth)
    (parameterAt : Subdivision.Endpoint → Canonical) (column : Column gridBudget depth parameterAt)
    (moves : ColumnMoves word parts parameterAt column) (point : Canonical)
    (value : PointFibre gridBudget point) (same : ∀ mix, parameterAt mix = point)
    (whole : ∀ mix, HEq (column word mix) value) (index : Fin parts.val.length)
    (label : Fin parameterDegree.value) : (moves.get index).1.matching.forward label = label := by
  let left := leftPosition word parts index
  let right := rightPosition word parts index
  have firstRead := same (word.get left)
  have lastRead := same (word.get right)
  have firstWhole : Eq.mp (congrArg (fun parameter => PointFibre gridBudget parameter) firstRead)
      (column word left) = value := by
    have actual := whole left
    cases firstRead
    exact eq_of_heq actual
  have lastWhole : Eq.mp (congrArg (fun parameter => PointFibre gridBudget parameter) lastRead)
      (column word right) = value := by
    have actual := whole right
    cases lastRead
    exact eq_of_heq actual
  exact (Move.matching_forward (moves.get index).1 label).trans
    (Moves.stationary_of_points (column word left) (column word right) value
      firstRead lastRead firstWhole lastWhole (moves.get index).1 label)

end ColumnMoves

end FibreGrid

end ReciprocalChordSampling.HomotopyPayment

namespace ReciprocalReflection

open ReciprocalChordSampling.HomotopyPayment
open ClearSheetContinuation (Subdivision)

variable {occurrences : saved.SourceOccurrences}

/-- Prepare one actual boundary column's directed moves once from the same radial clock payment.

The boundary flag selects its original spatial clock endpoint. Its whole
supplied column remains the source of every prepared MovePair; the local
margin is derived from the actual finite clock Selection internally.
-/
def prepareBoundaryMoves (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    (reciprocalScale : Fraction.Rational)
    (scaleRead : reciprocalScale = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1))
    {parameterDegree : Nat.Positive.RootDegree}
    (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree) {initial : Nat}
    (clocks : Search.Selection (entry.clockCoefficient source reciprocalScale) initial budget.bound)
    {depth : Nat} (later : clocks.stage ≤ depth) (word : ClockWord depth) (parts : FibreGrid.ClockEdges depth)
    (right : Bool)
    (column : Column budget depth (fun mix => entry.point source (if right then 1 else 0) mix.parameter)) :
    FibreGrid.ColumnMoves word parts _ column := by
  let parameterAt := fun time mix : Subdivision.Endpoint => entry.point source time.parameter mix.parameter
  have paid : FibreGrid.CellSmall budget depth parameterAt :=
    entry.cell_small source reciprocalScale scaleRead budget clocks depth later
  have small (index : Fin parts.val.length) :
      let a := entry.point source (if right then 1 else 0)
        (word.get (FibreGrid.leftPosition word parts index)).parameter
      let b := entry.point source (if right then 1 else 0)
        (word.get (FibreGrid.rightPosition word parts index)).parameter
      normSq (a - b) < budget.bound ∧ normSq (b - a) < budget.bound := by
    cases right with
    | false =>
        have original := FibreGrid.vertical_small word paid parts index word.first
        have read := congrArg Subdivision.Endpoint.parameter word.get_first
        exact Eq.mp (congrArg (fun time : Fraction.Rational =>
          normSq (entry.point source time (word.get (FibreGrid.leftPosition word parts index)).parameter -
            entry.point source time (word.get (FibreGrid.rightPosition word parts index)).parameter) < budget.bound ∧
          normSq (entry.point source time (word.get (FibreGrid.rightPosition word parts index)).parameter -
            entry.point source time (word.get (FibreGrid.leftPosition word parts index)).parameter) < budget.bound)
          read) original
    | true =>
        have original := FibreGrid.vertical_small word paid parts index word.last
        have read := congrArg Subdivision.Endpoint.parameter word.get_last
        exact Eq.mp (congrArg (fun time : Fraction.Rational =>
          normSq (entry.point source time (word.get (FibreGrid.leftPosition word parts index)).parameter -
            entry.point source time (word.get (FibreGrid.rightPosition word parts index)).parameter) < budget.bound ∧
          normSq (entry.point source time (word.get (FibreGrid.rightPosition word parts index)).parameter -
            entry.point source time (word.get (FibreGrid.leftPosition word parts index)).parameter) < budget.bound)
          read) original
  exact FibreGrid.prepareColumnMoves word parts _ column small

/-- Retag the same two directed boundary transports to the actual cyclic successor's whole column.

The original perimeter endpoint equation only transports external point
indices. Both complete original Move matching values are retained at
every bounded edge occurrence, rather than prepared on the successor.
-/
def cyclicMoves (entry : ReciprocalReflection occurrences) (index : Fin saved.keys.length)
    {parameterDegree : Nat.Positive.RootDegree}
    {budget : Preparation.Budget entry.floor entry.ceiling parameterDegree} {depth : Nat}
    (word : ClockWord depth) (parts : FibreGrid.ClockEdges depth)
    (column : Column budget depth (fun mix =>
      entry.point (Fin.cast saved.positions_length.symm index) 1 mix.parameter))
    (moves : FibreGrid.ColumnMoves word parts _ column) :
    {value : FibreGrid.ColumnMoves word parts _ (entry.cyclicColumn index column) // ∀ edge,
      (value.get edge).1.matching = (moves.get edge).1.matching ∧
      (value.get edge).2.matching = (moves.get edge).2.matching} :=
  FibreGrid.ColumnMoves.atParameters word parts _ _ column
    (fun mix => entry.cyclic index mix.parameter) moves

/-- Construct the radial grid's moves from its paid clocks and two actual retained boundary-move columns.

All local bounds follow from the original finite Selection and actual
two-clock radial estimate. Supplied boundary MovePairs are reused whole;
only horizontal and interior vertical pairs run the original constructors.
-/
def prepareMoves (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    (reciprocalScale : Fraction.Rational)
    (scaleRead : reciprocalScale = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1))
    {parameterDegree : Nat.Positive.RootDegree}
    (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree) {initial : Nat}
    (clocks : Search.Selection (entry.clockCoefficient source reciprocalScale) initial budget.bound)
    {depth : Nat} (later : clocks.stage ≤ depth)
    {first : Column budget depth (fun mix => entry.point source 0 mix.parameter)}
    {last : Column budget depth (fun mix => entry.point source 1 mix.parameter)}
    (grid : FibreGrid budget depth (fun time mix => entry.point source time.parameter mix.parameter) first last)
    (parts : FibreGrid.ClockEdges depth)
    (firstMoves : FibreGrid.ColumnMoves grid.word parts _ first)
    (lastMoves : FibreGrid.ColumnMoves grid.word parts _ last) : FibreGrid.Moves grid :=
  FibreGrid.prepareWithColumns grid parts firstMoves lastMoves
    (entry.cell_small source reciprocalScale scaleRead budget clocks depth later)

end ReciprocalReflection

end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences

end PuncturedFaces.CellMeshes.Refinement.Exteriors

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
