module

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rectangle.Partition.Transport.Rows
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Coordinates
import Purelib.Data.Fin.Bijection.Path
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Subtraction

/-! Ordered row actions of the same retained reciprocal homotopy moves. -/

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

namespace ColumnMoves

/-- Compose the positive actions of the same retained complete boundary-move vector in original clock order. -/
def matching {parameterAt : Subdivision.Endpoint → Canonical}
    {column : Column gridBudget depth parameterAt} (word : ClockWord depth) (parts : ClockEdges depth)
    (moves : ColumnMoves word parts parameterAt column) :
    Fin.Bijection parameterDegree.value parameterDegree.value :=
  Fin.Bijection.along id (List.ofFn fun index : Fin parts.val.length => (moves.get index).1.matching)

/-- Read the same complete column action as the ordered word of its retained positive moves. -/
theorem matching_word {parameterAt : Subdivision.Endpoint → Canonical}
    {column : Column gridBudget depth parameterAt} (word : ClockWord depth) (parts : ClockEdges depth)
    (moves : ColumnMoves word parts parameterAt column) :
    matching word parts moves =
      Fin.Bijection.along id (List.ofFn fun index : Fin parts.val.length => (moves.get index).1.matching) := (rfl)

/-- Equal directed move entries give the same complete ordered matching on the retained word. -/
theorem matching_congr {parameterAt other : Subdivision.Endpoint → Canonical}
    {first : Column gridBudget depth parameterAt} {last : Column gridBudget depth other}
    (word : ClockWord depth) (parts : ClockEdges depth)
    (source : ColumnMoves word parts parameterAt first) (target : ColumnMoves word parts other last)
    (entries : ∀ index, (source.get index).1.matching = (target.get index).1.matching) :
    matching word parts source = matching word parts target :=
  (matching_word word parts source).trans
    ((congrArg (Fin.Bijection.along id) (List.OfFn.Basic.ofFn_congr entries)).trans
      (matching_word word parts target).symm)

/-- Whole column retagging keeps the exact positive ordered action. -/
theorem atParameters_matching (word : ClockWord depth) (parts : ClockEdges depth)
    (parameterAt other : Subdivision.Endpoint → Canonical) (column : Column gridBudget depth parameterAt)
    (same : ∀ mix, parameterAt mix = other mix) (moves : ColumnMoves word parts parameterAt column)
    (label : Fin parameterDegree.value) :
    (matching word parts (atParameters word parts parameterAt other column same moves).val).forward label =
      (matching word parts moves).forward label := by
  have entries := List.OfFn.Basic.ofFn_congr (fun index =>
    ((atParameters word parts parameterAt other column same moves).property index).1)
  exact congrArg (fun values : List (Fin.Bijection parameterDegree.value parameterDegree.value) =>
    (Fin.Bijection.along id values).forward label) entries

/-- Changing the clock word's proof-bearing presentation retains the same complete column action. -/
theorem atWord_matching {word other : ClockWord depth} (same : word = other) (parts : ClockEdges depth)
    (parameterAt : Subdivision.Endpoint → Canonical) (column : Column gridBudget depth parameterAt)
    (moves : ColumnMoves word parts parameterAt column) (label : Fin parameterDegree.value) :
    (matching other parts (atWord same parts parameterAt column moves)).forward label =
      (matching word parts moves).forward label := by
  cases same
  have retained := eq_of_heq (atWord_data rfl parts parameterAt column moves)
  exact congrArg (fun values : ColumnMoves word parts parameterAt column =>
    (matching word parts values).forward label) retained

/-- The complete ordered action of an actual constant whole-fibre column is the identity. -/
theorem stationary (word : ClockWord depth) (parts : ClockEdges depth)
    (parameterAt : Subdivision.Endpoint → Canonical) (column : Column gridBudget depth parameterAt)
    (moves : ColumnMoves word parts parameterAt column) (point : Canonical)
    (firstValue : PointFibre gridBudget point) (same : ∀ mix, parameterAt mix = point)
    (whole : ∀ mix, HEq (column word mix) firstValue) (label : Fin parameterDegree.value) :
    (matching word parts moves).forward label = label := by
  have fold (values : List (Fin.Bijection parameterDegree.value parameterDegree.value))
      (fixed : ∀ value ∈ values, ∀ index, value.forward index = index) (index : Fin parameterDegree.value) :
      (Fin.Bijection.along id values).forward index = index := by
    induction values generalizing index with
    | nil => rfl
    | cons head tail ih =>
        change (Fin.Bijection.along id tail).forward (head.forward index) = index
        exact (ih (fun entry member => fixed entry (List.mem_cons_of_mem head member))
          (head.forward index)).trans (fixed head List.mem_cons_self index)
  apply fold
  intro value member index
  rcases List.OfFn.Basic.mem_ofFn.mp member with ⟨edge, read⟩
  exact (congrArg (fun action : Fin.Bijection parameterDegree.value parameterDegree.value =>
    action.forward index) read).symm.trans
      (edge_stationary word parts parameterAt column moves point firstValue same whole edge index)

end ColumnMoves

namespace Moves

variable {grid : FibreGrid gridBudget depth parameterAt firstColumn lastColumn}

section RowCancellation

open Purelib.Data.List

/-- Compose the original positive horizontal moves of one retained row in their saved occurrence order.

The bounded edge table is materialized once from the same cached moves.
Each step uses its original target classification and bounded inverse;
the ordered fold preserves repeated and stationary occurrences.
-/
def row (moves : Moves grid) (mix : Fin moves.original.word.val.length) :
    Fin.Bijection parameterDegree.value parameterDegree.value :=
  let entries := List.ofFn fun index : Fin moves.parts.val.length =>
    ((moves.horizontal mix index).1).matching
  Fin.Bijection.along id entries

/-- The original row value is the ordered fold of its same cached move matchings.

Only this defining readback reduces the opaque row constructor. Its
complete bijection data, including the original inverse procedures,
remain exactly the retained ordered word of actual local moves.
-/
theorem row_value (moves : Moves grid) (mix : Fin moves.original.word.val.length) :
    moves.row mix = Fin.Bijection.along id
      (List.ofFn fun index : Fin moves.parts.val.length => ((moves.horizontal mix index).1).matching) := by
  rfl

/-- The retained endpoint word has one more position than the same saved edge-occurrence table. -/
private theorem point_count_eq (moves : Moves grid) :
    moves.original.word.val.length = moves.parts.val.length + 1 :=
  moves.original.word.length_eq.trans
    (congrArg (fun count : Nat => count + 1) (congrArg List.length moves.parts.property)).symm

/-- Compose one actual retained vertical column in its original positive clock order. -/
def column (moves : Moves grid) (time : Fin moves.original.word.val.length) :
    Fin.Bijection parameterDegree.value parameterDegree.value :=
  let entries := List.ofFn fun index : Fin moves.parts.val.length => ((moves.vertical index time).1).matching
  Fin.Bijection.along id entries

/-- The column fold retains the complete ordered original directed-matching values. -/
theorem column_value (moves : Moves grid) (time : Fin moves.original.word.val.length) :
    moves.column time = Fin.Bijection.along id
      (List.ofFn fun index : Fin moves.parts.val.length => ((moves.vertical index time).1).matching) := by
  rfl

/-- Actual local cell commutation compares both full rows with their two retained moving column actions.

The boundary transports remain present and keep their original direction.
Only the fixed-endpoint chord specialization can remove them by its
complete original fibre identities and stationary move law.
-/
theorem rows_commute (moves : Moves grid) (label : Fin parameterDegree.value) :
    (moves.column moves.original.word.last).forward
        ((moves.row moves.original.word.first).forward label) =
      (moves.row moves.original.word.last).forward
        ((moves.column moves.original.word.first).forward label) := by
  let position (index : Fin (moves.parts.val.length + 1)) : Fin moves.original.word.val.length :=
    Fin.cast (point_count_eq moves).symm index
  have atLeft (index : Fin moves.parts.val.length) :
      position index.castSucc = leftPosition moves.original.word moves.parts index := by
    apply Fin.ext
    rfl
  have atRight (index : Fin moves.parts.val.length) :
      position index.succ = rightPosition moves.original.word moves.parts index := by
    apply Fin.ext
    rfl
  have atFirst : position 0 = moves.original.word.first := by
    apply Fin.ext
    rfl
  have atLast : position (Fin.last moves.parts.val.length) = moves.original.word.last := by
    apply Fin.ext
    change moves.parts.val.length = moves.original.word.val.length - 1
    rewrite [point_count_eq moves]
    exact (Nat.Subtraction.add_sub_cancel_right moves.parts.val.length 1).symm
  let horizontal := fun mix : Fin (moves.parts.val.length + 1) =>
    fun index : Fin moves.parts.val.length => ((moves.horizontal (position mix) index).1).matching
  let vertical := fun index : Fin moves.parts.val.length =>
    fun time : Fin (moves.parts.val.length + 1) => ((moves.vertical index (position time)).1).matching
  have cells (mix time : Fin moves.parts.val.length) (index : Fin parameterDegree.value) :
      (vertical mix time.succ).forward ((horizontal mix.castSucc time).forward index) =
        (horizontal mix.succ time).forward ((vertical mix time.castSucc).forward index) := by
    change ((moves.vertical mix (position time.succ)).1).matching.forward
        (((moves.horizontal (position mix.castSucc) time).1).matching.forward index) =
      ((moves.horizontal (position mix.succ) time).1).matching.forward
        (((moves.vertical mix (position time.castSucc)).1).matching.forward index)
    rewrite [Move.matching_forward, Move.matching_forward, Move.matching_forward, Move.matching_forward,
      atRight time, atLeft mix, atRight mix, atLeft time]
    exact moves.cell_commute time mix index
  have rectangle := Transport.indexed_rows_commute horizontal vertical cells label
  change (moves.column (position (Fin.last moves.parts.val.length))).forward
      ((moves.row (position 0)).forward label) =
    (moves.row (position (Fin.last moves.parts.val.length))).forward
      ((moves.column (position 0)).forward label) at rectangle
  rewrite [atFirst, atLast] at rectangle
  exact rectangle

section FixedColumns

variable {payment : HomotopyPayment sampling parameterDegree} {edge : Subdivision.ParameterEdge}
  {first : PointFibre payment.budget ((occurrences.get source).point edge.left.parameter)⁻¹}
  {last : PointFibre payment.budget ((occurrences.get source).point edge.right.parameter)⁻¹}

variable {fixedGrid : FibreGrid.Fixed payment edge first last}

/-- The same cached homotopy moves give equal positive actions on their first and final rows.

Only original bounded positions index the local moves. Their four-corner
return equations supply cell commutation, and the complete original
endpoint-fibre readbacks make both endpoint columns stationary. No
coordinate lookup or additional fibre construction is used.
-/
theorem row_eq (moves : Moves fixedGrid)
    (label : Fin parameterDegree.value) :
    (moves.row moves.original.word.first).forward label =
      (moves.row moves.original.word.last).forward label := by
  let position (index : Fin (moves.parts.val.length + 1)) : Fin moves.original.word.val.length :=
    Fin.cast (point_count_eq moves).symm index
  have atLeft (index : Fin moves.parts.val.length) :
      position index.castSucc = leftPosition moves.original.word moves.parts index := by
    apply Fin.ext
    rfl
  have atRight (index : Fin moves.parts.val.length) :
      position index.succ = rightPosition moves.original.word moves.parts index := by
    apply Fin.ext
    rfl
  have atFirst : position 0 = moves.original.word.first := by
    apply Fin.ext
    rfl
  have atLast : position (Fin.last moves.parts.val.length) = moves.original.word.last := by
    apply Fin.ext
    change moves.parts.val.length = moves.original.word.val.length - 1
    rewrite [point_count_eq moves]
    exact (Nat.Subtraction.add_sub_cancel_right moves.parts.val.length 1).symm
  let horizontal := fun mix : Fin (moves.parts.val.length + 1) =>
    fun index : Fin moves.parts.val.length => ((moves.horizontal (position mix) index).1).matching
  let vertical := fun index : Fin moves.parts.val.length =>
    fun time : Fin (moves.parts.val.length + 1) => ((moves.vertical index (position time)).1).matching
  have cells (mix time : Fin moves.parts.val.length) (index : Fin parameterDegree.value) :
      (vertical mix time.succ).forward ((horizontal mix.castSucc time).forward index) =
        (horizontal mix.succ time).forward ((vertical mix time.castSucc).forward index) := by
    change ((moves.vertical mix (position time.succ)).1).matching.forward
        (((moves.horizontal (position mix.castSucc) time).1).matching.forward index) =
      ((moves.horizontal (position mix.succ) time).1).matching.forward
        (((moves.vertical mix (position time.castSucc)).1).matching.forward index)
    rewrite [Move.matching_forward, Move.matching_forward, Move.matching_forward, Move.matching_forward,
      atRight time, atLeft mix, atRight mix, atLeft time]
    exact moves.cell_commute time mix index
  have sourceStationary (mix : Fin moves.parts.val.length) (index : Fin parameterDegree.value) :
      (vertical mix 0).forward index = index := by
    change ((moves.vertical mix (position 0)).1).matching.forward index = index
    have positionRead := congrArg
      (fun time : Fin moves.original.word.val.length =>
        ((moves.vertical mix time).1).targetIndex index) atFirst
    exact (Move.matching_forward _ index).trans
      (positionRead.trans (moves.vertical_first (payment := payment) mix index))
  have targetStationary (mix : Fin moves.parts.val.length) (index : Fin parameterDegree.value) :
      (vertical mix (Fin.last moves.parts.val.length)).forward index = index := by
    change ((moves.vertical mix (position (Fin.last moves.parts.val.length))).1).matching.forward index = index
    have positionRead := congrArg
      (fun time : Fin moves.original.word.val.length =>
        ((moves.vertical mix time).1).targetIndex index) atLast
    exact (Move.matching_forward _ index).trans
      (positionRead.trans (moves.vertical_last (payment := payment) mix index))
  have rows := Transport.indexed_rows_eq horizontal vertical cells sourceStationary targetStationary label
  have rowRead (mix : Fin (moves.parts.val.length + 1)) :
      (moves.row (position mix)).forward label =
        (Fin.Bijection.along id (List.ofFn (horizontal mix))).forward label :=
    congrArg (fun action : Fin.Bijection parameterDegree.value parameterDegree.value =>
      action.forward label) (moves.row_value (position mix))
  have sourceRead := congrArg (fun mix => (moves.row mix).forward label) atFirst
  have targetRead := congrArg (fun mix => (moves.row mix).forward label) atLast
  exact sourceRead.symm.trans ((rowRead 0).trans
    (rows.trans ((rowRead (Fin.last moves.parts.val.length)).symm.trans targetRead)))

end FixedColumns

/-- The original bounded row positions have exactly the saved horizontal rectangle-edge word.

The two endpoints of every retained occurrence are read through the same
EndpointWord indices. Materializing those entries preserves their order,
and only the original endpoint parameters are mapped to coordinates.
-/
theorem row_coordinates (moves : Moves grid) (height : Fraction.Rational) :
    (List.ofFn fun index : Fin moves.parts.val.length =>
      ((⟨(moves.original.word.get (leftPosition moves.original.word moves.parts index)).parameter, height⟩ : Canonical),
        (⟨(moves.original.word.get
          (rightPosition moves.original.word moves.parts index)).parameter, height⟩ : Canonical))) =
      PreparedBoxBoundary.horizontalEdges depth 0 1 height := by
  let coordinate : Subdivision.ParameterEdge → Canonical × Canonical := fun part =>
    (⟨part.left.parameter, height⟩, ⟨part.right.parameter, height⟩)
  have endpoints := OfFn.Basic.ofFn_congr (fun index : Fin moves.parts.val.length =>
    congrArg₂ (fun left right : Subdivision.Endpoint =>
      ((⟨left.parameter, height⟩ : Canonical), (⟨right.parameter, height⟩ : Canonical)))
      (get_leftPosition moves.original.word moves.parts index)
      (get_rightPosition moves.original.word moves.parts index))
  have mapped := OfFn.Basic.map_ofFn
    (function := fun index : Fin moves.parts.val.length => moves.parts.val[index.val]'index.isLt)
    (transform := coordinate)
  have materialized := congrArg (fun parts : List Subdivision.ParameterEdge => parts.map coordinate)
    (OfFn.Basic.ofFn_getElem moves.parts.val)
  have original := congrArg (fun parts : List Subdivision.ParameterEdge => parts.map coordinate) moves.parts.property
  exact endpoints.trans (mapped.symm.trans (materialized.trans
    (original.trans (Subdivision.dyadicEdges_horizontal depth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩ height))))

end RowCancellation

end Moves

/-- The first prepared grid column has the same complete action as its retained supplied move vector. -/
theorem prepareWithColumns_first_column
    (grid : FibreGrid gridBudget depth parameterAt firstColumn lastColumn) (parts : ClockEdges depth)
    (firstMoves : ColumnMoves grid.word parts _ firstColumn)
    (lastMoves : ColumnMoves grid.word parts _ lastColumn)
    (cellSmall : CellSmall gridBudget depth parameterAt) (label : Fin parameterDegree.value) :
    let moves := prepareWithColumns grid parts firstMoves lastMoves cellSmall
    (moves.column moves.original.word.first).forward label =
      (ColumnMoves.matching grid.word parts firstMoves).forward label := by
  let moves := prepareWithColumns grid parts firstMoves lastMoves cellSmall
  have sizeRead := congrArg (fun value : ClockEdges depth => value.val.length)
    (prepareWithColumns_parts grid parts firstMoves lastMoves cellSmall)
  have entries := List.OfFn.Basic.ofFn_congr_size sizeRead
    (fun index : Fin moves.parts.val.length => (moves.vertical index moves.original.word.first).1.matching)
    (fun index : Fin parts.val.length => (firstMoves.get index).1.matching)
    (fun actual supplied same => by
      have indexRead : actual = Fin.cast sizeRead.symm supplied := Fin.ext same
      have selected := congrArg
        (fun index : Fin moves.parts.val.length => (moves.vertical index moves.original.word.first).1.matching)
        indexRead
      exact selected.trans (prepareWithColumns_first_matching grid parts firstMoves lastMoves cellSmall supplied).1)
  exact congrArg (fun values : List (Fin.Bijection parameterDegree.value parameterDegree.value) =>
    (Fin.Bijection.along id values).forward label) entries

/-- The final prepared grid column has the same complete action as its retained supplied move vector. -/
theorem prepareWithColumns_last_column
    (grid : FibreGrid gridBudget depth parameterAt firstColumn lastColumn) (parts : ClockEdges depth)
    (firstMoves : ColumnMoves grid.word parts _ firstColumn)
    (lastMoves : ColumnMoves grid.word parts _ lastColumn)
    (cellSmall : CellSmall gridBudget depth parameterAt) (label : Fin parameterDegree.value) :
    let moves := prepareWithColumns grid parts firstMoves lastMoves cellSmall
    (moves.column moves.original.word.last).forward label =
      (ColumnMoves.matching grid.word parts lastMoves).forward label := by
  let moves := prepareWithColumns grid parts firstMoves lastMoves cellSmall
  have sizeRead := congrArg (fun value : ClockEdges depth => value.val.length)
    (prepareWithColumns_parts grid parts firstMoves lastMoves cellSmall)
  have entries := List.OfFn.Basic.ofFn_congr_size sizeRead
    (fun index : Fin moves.parts.val.length => (moves.vertical index moves.original.word.last).1.matching)
    (fun index : Fin parts.val.length => (lastMoves.get index).1.matching)
    (fun actual supplied same => by
      have indexRead : actual = Fin.cast sizeRead.symm supplied := Fin.ext same
      have selected := congrArg
        (fun index : Fin moves.parts.val.length => (moves.vertical index moves.original.word.last).1.matching) indexRead
      exact selected.trans (prepareWithColumns_last_matching grid parts firstMoves lastMoves cellSmall supplied).1)
  exact congrArg (fun values : List (Fin.Bijection parameterDegree.value parameterDegree.value) =>
    (Fin.Bijection.along id values).forward label) entries

end FibreGrid

end ReciprocalChordSampling.HomotopyPayment

end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences

end PuncturedFaces.CellMeshes.Refinement.Exteriors

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
