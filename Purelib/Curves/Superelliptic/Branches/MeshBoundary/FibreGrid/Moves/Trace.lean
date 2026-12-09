module

public import
  Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves.Rows
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation
public import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Geometry.Rectangle.Partition.Transport.Rows
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Moves
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.OfFn.Basic
public import Purelib.Data.Fin.Bijection.Path
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Approximation.Rational.Geometric.Search

/-! Same-cache traces of the actual retained reciprocal homotopy rows. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Gaussian.Power.Bounds (inverseSlope)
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

open FibreGrid
open ClearSheetContinuation (Subdivision)

variable {occurrences : saved.SourceOccurrences} {source : Fin saved.positions.length}
  {lower upper : Fraction.Rational} {initial : Nat}
  {sampling : ReciprocalChordSampling occurrences source lower upper initial}
  {parameterDegree : Nat.Positive.RootDegree}

open Preparation.Budget (FibreAt Fibre Trace)
open Preparation.Budget.Trace (TargetFibres)
open Purelib.Data.List

namespace PointFibre

variable {gridLower gridUpper : Fraction.Rational}
  {gridBudget : Preparation.Budget gridLower gridUpper parameterDegree} {external : Canonical}

/-- Retag the same retained fibre at an explicitly identified external point value.

The supplied equality starts at the stored point, and the supplied bound
is its same scalar lower bound after transport. The original complete
fibre is returned; no root, realization or prepared frame is rebuilt.
-/
def atValue (entry : PointFibre gridBudget external) (parameter : Canonical)
    (same : entry.point = parameter) (paid : gridLower ≤ normSq parameter) :
    FibreAt gridBudget parameter paid := by
  cases same
  exact entry.fibre

/-- Scalar retagging preserves the complete certified fibre pair under its same point equality. -/
theorem atValue_data (entry : PointFibre gridBudget external) (parameter : Canonical)
    (same : entry.point = parameter) (paid : gridLower ≤ normSq parameter) :
    (⟨paid, entry.atValue parameter same paid⟩ : PSigma fun lower : gridLower ≤ normSq parameter =>
      FibreAt gridBudget parameter lower) =
      Eq.mp (congrArg (fun point : Canonical => PSigma fun lower : gridLower ≤ normSq point =>
        FibreAt gridBudget point lower) same)
        ⟨entry.lower_bound, entry.fibre⟩ := by
  cases same
  rfl

/-- The same original realization is retained by scalar retagging, with its whole value explicitly transported. -/
theorem atValue_original (entry : PointFibre gridBudget external) (parameter : Canonical)
    (same : entry.point = parameter) (paid : gridLower ≤ normSq parameter) :
    FibreAt.original (entry.atValue parameter same paid) =
      Eq.mp (congrArg (fun point : Canonical => Power.Frame.Realization point parameterDegree) same)
        (FibreAt.original entry.fibre) := by
  cases same
  rfl

/-- Transport an actual cached move through scalar retagging and the same retained node identities.

Equality elimination changes only the point and field indices. The result
retains the supplied move and its complete matching data, including the
original classification and inverse procedure.
-/
private def moveAt {firstExternal lastExternal : Canonical}
    (first : PointFibre gridBudget firstExternal) (last : PointFibre gridBudget lastExternal)
    (a b : Canonical) (aRead : first.point = a) (bRead : last.point = b)
    (aPaid : gridLower ≤ normSq a) (bPaid : gridLower ≤ normSq b)
    (sourceFibre : FibreAt gridBudget a aPaid)
    (targetFibre : FibreAt gridBudget b bPaid)
    (source_eq : sourceFibre = first.atValue a aRead aPaid) (target_eq : targetFibre = last.atValue b bRead bPaid)
    (move : Move (FibreAt.frame first.fibre) (FibreAt.frame last.fibre)) :
    {value : Move (FibreAt.frame sourceFibre) (FibreAt.frame targetFibre) //
      value.matching = move.matching} := by
  cases source_eq
  cases target_eq
  cases aRead
  cases bRead
  exact ⟨move, rfl⟩

/-- Read the same actual point, lower-bound proof and whole prepared fibre, forgetting only its external index.

The exact dependent tuple keeps the same numerical values. It neither
computes the external parameter nor prepares any root or owner bank.
-/
@[expose] def data (entry : PointFibre gridBudget external) :
    (parameter : Canonical) × PSigma fun paid : gridLower ≤ normSq parameter =>
      FibreAt gridBudget parameter paid := ⟨entry.point, entry.lower_bound, entry.fibre⟩

/-- Changing only the external scalar index leaves the same complete original numerical fibre data. -/
private theorem data_transport {a b : Canonical} (same : a = b) (entry : PointFibre gridBudget a) :
    (Eq.mp (congrArg (fun parameter : Canonical => PointFibre gridBudget parameter) same) entry).data = entry.data := by
  cases same
  rfl

/-- The original scalar retag law preserves the same complete numerical point/fibre tuple. -/
private theorem atValue_pack (entry : PointFibre gridBudget external) (parameter : Canonical)
    (same : entry.point = parameter) (paid : gridLower ≤ normSq parameter) :
    (⟨parameter, paid, entry.atValue parameter same paid⟩ :
      (point : Canonical) × PSigma fun lower : gridLower ≤ normSq point =>
        FibreAt gridBudget point lower) = entry.data := by
  have actual := entry.atValue_data parameter same paid
  cases same
  exact congrArg (fun value : (PSigma fun lower : gridLower ≤ normSq entry.point =>
    FibreAt gridBudget entry.point lower) =>
      (⟨entry.point, value⟩ : (point : Canonical) ×
        PSigma fun lower : gridLower ≤ normSq point => FibreAt gridBudget point lower)) actual

/-- Pointwise retagging of an actual trace preserves its retained terminal point-fibre data.

The trace and its complete target data are supplied values. The endpoint
readback transports those same numerical fields to the new parameter
programme without constructing another fibre, frame or move.
-/
theorem atValues_terminal_data
    {parameterAt otherParameterAt : Fraction.Rational → Canonical}
    {parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → gridLower ≤ normSq (parameterAt time)}
    (otherParameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → gridLower ≤ normSq (otherParameterAt time))
    (pointRead : ∀ time, parameterAt time = otherParameterAt time)
    {left : Subdivision.Endpoint} {first : Fibre gridBudget parameterAt parameterLower left}
    (actual : Trace gridBudget parameterAt parameterLower left first)
    (right : Subdivision.Endpoint) (endpoint : actual.endpoint = right)
    (target : PointFibre gridBudget external)
    (owned : (⟨parameterAt actual.endpoint.parameter,
      parameterLower actual.endpoint.parameter actual.endpoint.inside, actual.lastFibre⟩ :
      (point : Canonical) × PSigma fun paid : gridLower ≤ normSq point => FibreAt gridBudget point paid) =
        target.data) :
    let mapped := Trace.atValues otherParameterLower pointRead left first actual
    let ends : mapped.endpoint = right :=
      (Trace.atValues_endpoint otherParameterLower pointRead actual).trans endpoint
    (⟨otherParameterAt right.parameter, otherParameterLower right.parameter right.inside,
      mapped.fibreAt right ends⟩ :
      (point : Canonical) × PSigma fun paid : gridLower ≤ normSq point => FibreAt gridBudget point paid) =
        target.data :=
  (Trace.fibreAt_data gridBudget otherParameterAt otherParameterLower
    (Trace.atValues otherParameterLower pointRead left first actual) right
    ((Trace.atValues_endpoint otherParameterLower pointRead actual).trans endpoint)).trans
      ((Trace.atValues_terminal_data otherParameterLower pointRead actual).trans owned)

end PointFibre

namespace FibreGrid

variable {gridLower gridUpper : Fraction.Rational}
  {gridBudget : Preparation.Budget gridLower gridUpper parameterDegree} {depth : Nat}
  {parameterAt : Subdivision.Endpoint → Subdivision.Endpoint → Canonical}
  {firstColumn : Column gridBudget depth
    (fun mix => parameterAt ⟨0, ⟨Fraction.Order.Basic.le_refl _, zero_le_one⟩⟩ mix)}
  {lastColumn : Column gridBudget depth
    (fun mix => parameterAt ⟨1, ⟨zero_le_one, Fraction.Order.Basic.le_refl _⟩⟩ mix)}

namespace Moves

variable {grid : FibreGrid gridBudget depth parameterAt firstColumn lastColumn}

/-- Reindex the same actual move by equality of its original bounded endpoint positions. -/
private def moveAtPositions (moves : Moves grid) (mix : Fin moves.original.word.val.length)
    (a b sourcePosition targetPosition : Fin moves.original.word.val.length)
    (aRead : a = sourcePosition) (bRead : b = targetPosition)
    (move : Move (FibreAt.frame (moves.original.get mix sourcePosition).fibre)
      (FibreAt.frame (moves.original.get mix targetPosition).fibre)) :
    {value : Move (FibreAt.frame (moves.original.get mix a).fibre)
      (FibreAt.frame (moves.original.get mix b).fibre) // value.matching = move.matching} := by
  cases aRead
  cases bRead
  exact ⟨move, rfl⟩

set_option genInjectivity false in
/-- The total row program, its retained target tail and same-cache node/move views with their packed original trace.

All numerical caches are values. The program is the same original H at the
saved row clock, and the target tail is read from its original endpoint
word. The trace retains typed terminal-fibre and ordered matching laws;
these are proved by construction, not supplied as chart certificates.
-/
structure RowTrace (moves : Moves grid) (mix : Fin moves.original.word.val.length)
    (rowProgram : Fraction.Rational → Canonical) : Type 2 where
  /-- The retained total parameter program with its pointwise equality to `rowProgram`. -/
  programData : {value : Fraction.Rational → Canonical // ∀ time, value time = rowProgram time}
  /-- The unit-domain lower bound certificate for the retained parameter program. -/
  parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → gridLower ≤ normSq (programData.val time)
  /-- The retained target-list tail with its equality to the original row endpoint word. -/
  targetsData : {values : List Subdivision.Endpoint //
    (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) :: values = moves.original.word.val}
  /-- The retained converted original fibres at every bounded node position. -/
  nodesData : TargetFibres gridBudget programData.val parameterLower
    ((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) :: targetsData.val)
  /-- The retained cached positive moves between consecutive row nodes. -/
  stepsData : DependentVector fun index : Fin targetsData.val.length =>
    Move (Fibre.frame (nodesData.get index.castSucc))
      (Fibre.frame (nodesData.get index.succ))
  /-- The packed original trace with its target, endpoint, terminal-fibre and matching certificates. -/
  actualData : {actual : Trace gridBudget programData.val parameterLower
    ⟨0, by constructor <;> decide⟩ (nodesData.get 0) //
    actual.targets = targetsData.val ∧
    actual.endpoint = Subdivision.finalTarget ⟨0, by constructor <;> decide⟩ targetsData.val ∧
    (∀ same : actual.endpoint = Subdivision.finalTarget ⟨0, by constructor <;> decide⟩ targetsData.val,
      actual.fibreAt (Subdivision.finalTarget ⟨0, by constructor <;> decide⟩ targetsData.val) same =
        TargetFibres.final gridBudget programData.val parameterLower
          ⟨0, by constructor <;> decide⟩ (nodesData.get 0)
          ((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) :: targetsData.val) nodesData) ∧
    ∀ label, actual.matching.forward label = (moves.row mix).forward label}

namespace RowTrace

variable {moves : Moves grid} {mix : Fin moves.original.word.val.length}
  {rowProgram : Fraction.Rational → Canonical}

/-- Read the retained total parameter program of the same original row. -/
@[expose] def program (saved : RowTrace moves mix rowProgram) : Fraction.Rational → Canonical :=
  saved.programData.val

/-- The retained program has the original H reading at its same saved row clock. -/
theorem program_eq (saved : RowTrace moves mix rowProgram) (time : Fraction.Rational) :
    saved.program time = rowProgram time := saved.programData.property time

/-- The original unit-domain payment applies to the retained total program. -/
theorem parameter_lower (saved : RowTrace moves mix rowProgram) (time : Fraction.Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    gridLower ≤ normSq (saved.program time) := saved.parameterLower time inside

/-- Read the original target-list tail retained before the node callbacks. -/
@[expose] def targets (saved : RowTrace moves mix rowProgram) : List Subdivision.Endpoint :=
  saved.targetsData.val

/-- The retained initial-plus-target word is exactly the original row endpoint word. -/
theorem word_eq (saved : RowTrace moves mix rowProgram) :
    (⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) :: saved.targets = moves.original.word.val :=
  saved.targetsData.property

/-- Read the same converted original fibres at every retained bounded node position. -/
@[expose] def nodes (saved : RowTrace moves mix rowProgram) :
    TargetFibres gridBudget saved.program saved.parameter_lower
      ((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) :: saved.targets) := saved.nodesData

/-- Read the same cached positive moves, transported only through their actual scalar and node identities. -/
@[expose] def steps (saved : RowTrace moves mix rowProgram) :
    DependentVector fun index : Fin saved.targets.length =>
      Move (Fibre.frame (saved.nodes.get index.castSucc))
        (Fibre.frame (saved.nodes.get index.succ)) := saved.stepsData

/-- Read the original packed trace with its retained source-fibre value. -/
@[expose] def actual (saved : RowTrace moves mix rowProgram) :
    Trace gridBudget saved.program saved.parameter_lower
      ⟨0, by constructor <;> decide⟩ (saved.nodes.get 0) := saved.actualData.val

/-- The packed trace retains the exact target tail and its original multiplicities. -/
theorem actual_targets (saved : RowTrace moves mix rowProgram) : saved.actual.targets = saved.targets :=
  saved.actualData.property.1

/-- The actual endpoint is the final target of that same retained word. -/
theorem endpoint (saved : RowTrace moves mix rowProgram) :
    saved.actual.endpoint = Subdivision.finalTarget ⟨0, by constructor <;> decide⟩ saved.targets :=
  saved.actualData.property.2.1

/-- The typed final fibre is the whole original final node, with its complete realization and prepared frame. -/
theorem terminal (saved : RowTrace moves mix rowProgram) :
    saved.actual.fibreAt (Subdivision.finalTarget ⟨0, by constructor <;> decide⟩ saved.targets) saved.endpoint =
      TargetFibres.final gridBudget saved.program saved.parameter_lower
        ⟨0, by constructor <;> decide⟩ (saved.nodes.get 0)
        ((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) :: saved.targets) saved.nodes :=
  saved.actualData.property.2.2.1 saved.endpoint

/-- The packed trace applies the same original cached positive-row matching at every root label. -/
theorem matching (saved : RowTrace moves mix rowProgram) (label : Fin parameterDegree.value) :
    saved.actual.matching.forward label = (moves.row mix).forward label :=
  saved.actualData.property.2.2.2 label

variable (moves) (mix)

/-- Read the same bounded original Grid position corresponding to an actual retained row node occurrence. -/
def originalPosition (row : RowTrace moves mix rowProgram)
    (index : Fin ((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) :: row.targets).length) :
    Fin moves.original.word.val.length := Fin.cast (congrArg List.length row.word_eq) index

/-- The first actual row node reads the original first bounded spatial position. -/
theorem originalPosition_first (row : RowTrace moves mix rowProgram) :
    originalPosition moves mix row ⟨0, Nat.zero_lt_succ row.targets.length⟩ = moves.original.word.first := by
  apply Fin.ext
  rfl

/-- The final actual row node reads the original final bounded spatial position. -/
theorem originalPosition_last (row : RowTrace moves mix rowProgram) :
    originalPosition moves mix row (Fin.last row.targets.length) = moves.original.word.last := by
  apply Fin.ext
  have size := congrArg List.length row.word_eq
  have shifted := congrArg (fun length : Nat => length - 1) size
  exact (Nat.add_sub_cancel row.targets.length 1).symm.trans shifted

/-- The original cached Grid point equals the same actual row-program reading at its same bounded node occurrence. -/
theorem originalPosition_point (row : RowTrace moves mix rowProgram)
    (point_eq : ∀ clock : Subdivision.Endpoint,
      rowProgram clock.parameter = parameterAt clock (moves.original.word.get mix))
    (index : Fin ((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) :: row.targets).length) :
    (moves.original.get mix (originalPosition moves mix row index)).point =
      row.program (((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ::
        row.targets)[index.val]'index.isLt).parameter := by
  have selected :
      (((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) :: row.targets)[index.val]'index.isLt) =
        moves.original.word.val[(originalPosition moves mix row index).val]'
          (originalPosition moves mix row index).isLt :=
    getElem_congr row.word_eq rfl index.isLt
  have clockRead := congrArg (fun clock : Subdivision.Endpoint =>
    parameterAt clock (moves.original.word.get mix)) selected.symm
  exact (PointFibre.point_eq (moves.original.get mix (originalPosition moves mix row index))).trans
    (clockRead.trans ((point_eq _).symm.trans (row.program_eq _).symm))

variable {moves} {mix}

/-- Every actual generic row retains the original complete dyadic target tail at its same depth. -/
theorem targets_dyadic (row : RowTrace moves mix rowProgram) :
    row.actual.targets = Subdivision.dyadicTargets depth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩ :=
  row.actual_targets.trans (congrArg List.tail (row.word_eq.trans moves.original.word.property))

/-- Every actual generic row reaches the same complete original unit endpoint. -/
theorem endpoint_one (row : RowTrace moves mix rowProgram) :
    row.actual.endpoint = (⟨1, by constructor <;> decide⟩ : Subdivision.Endpoint) :=
  row.endpoint.trans ((congrArg (Subdivision.finalTarget ⟨0, by constructor <;> decide⟩)
    (congrArg List.tail (row.word_eq.trans moves.original.word.property))).trans
      (Subdivision.dyadicTargets_finalTarget depth
        ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩))

end RowTrace

namespace RowTrace

/-- Pack one actual generic row from the same cached fibres and Moves without another preparation.

The total numerical program is a supplied value. Its pointwise reading
identifies the original grid positions, and the same scalar-cell payment
supplies each complete horizontal-side bound. No matching is assumed.
-/
def prepare (moves : Moves grid) (mix : Fin moves.original.word.val.length)
    (program : Fraction.Rational → Canonical)
    (point_eq : ∀ clock : Subdivision.Endpoint,
      program clock.parameter = parameterAt clock (moves.original.word.get mix))
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → gridLower ≤ normSq (program time))
    (cellSmall : CellSmall gridBudget depth parameterAt) : RowTrace moves mix program := by
  let word := moves.original.word
  let zero : Subdivision.Endpoint := ⟨0, by constructor <;> decide⟩
  let targets := word.val.tail
  have tailRead : targets = Subdivision.dyadicTargets depth
      zero ⟨1, by constructor <;> decide⟩ := congrArg List.tail word.property
  have wordRead : zero :: targets = word.val :=
    (congrArg (List.cons zero) tailRead).trans word.property.symm
  have countRead : targets.length = moves.parts.val.length :=
    (congrArg List.length tailRead).trans
      ((Subdivision.dyadicTargets_length depth zero ⟨1, by constructor <;> decide⟩).trans
        ((Subdivision.dyadicEdges_length depth zero ⟨1, by constructor <;> decide⟩).symm.trans
          (congrArg List.length moves.parts.property).symm))
  let position (index : Fin (zero :: targets).length) : Fin word.val.length :=
    Fin.cast (congrArg List.length wordRead) index
  let toEdge (index : Fin targets.length) : Fin moves.parts.val.length := Fin.cast countRead index
  have positionRead (index : Fin (zero :: targets).length) :
      word.get (position index) = (zero :: targets)[index.val]'index.isLt := by
    have selected : (zero :: targets)[index.val]'index.isLt =
        word.val[(position index).val]'(position index).isLt :=
      getElem_congr wordRead rfl index.isLt
    exact selected.symm
  have atLeft (index : Fin targets.length) :
      position index.castSucc = leftPosition moves.original.word moves.parts (toEdge index) := by
    apply Fin.ext
    rfl
  have atRight (index : Fin targets.length) :
      position index.succ = rightPosition moves.original.word moves.parts (toEdge index) := by
    apply Fin.ext
    rfl
  have readLeft (index : Fin targets.length) :
      (zero :: targets)[index.castSucc.val]'index.castSucc.isLt =
        (moves.parts.val[(toEdge index).val]'(toEdge index).isLt).left :=
    (positionRead index.castSucc).symm.trans
      ((congrArg word.get (atLeft index)).trans
        (get_leftPosition moves.original.word moves.parts (toEdge index)))
  have readRight (index : Fin targets.length) :
      (zero :: targets)[index.succ.val]'index.succ.isLt =
        (moves.parts.val[(toEdge index).val]'(toEdge index).isLt).right :=
    (positionRead index.succ).symm.trans
      ((congrArg word.get (atRight index)).trans
        (get_rightPosition moves.original.word moves.parts (toEdge index)))
  have pointRead (index : Fin (zero :: targets).length) :
      PointFibre.point (moves.original.get mix (position index)) =
        program ((zero :: targets)[index.val]'index.isLt).parameter :=
    (PointFibre.point_eq (moves.original.get mix (position index))).trans
      ((congrArg (fun clock : Subdivision.Endpoint => parameterAt clock (word.get mix))
        (positionRead index)).trans (point_eq _).symm)
  let nodeAt := fun index : Fin (zero :: targets).length =>
    PointFibre.atValue (moves.original.get mix (position index))
      (program ((zero :: targets)[index.val]'index.isLt).parameter) (pointRead index)
      (parameterLower _ ((zero :: targets)[index.val]'index.isLt).inside)
  let nodes : TargetFibres gridBudget program parameterLower (zero :: targets) :=
    DependentVector.ofFn (fun index => nodeAt index)
  have nodeRead (index : Fin (zero :: targets).length) : nodes.get index = nodeAt index :=
    DependentVector.ofFn_get (fun index => nodeAt index) index
  let certifyStep := fun index : Fin targets.length =>
    let original := (moves.horizontal mix (toEdge index)).1
    let positioned := moveAtPositions moves mix
      (position index.castSucc) (position index.succ)
      (leftPosition moves.original.word moves.parts (toEdge index))
      (rightPosition moves.original.word moves.parts (toEdge index))
      (atLeft index) (atRight index) original
    let retained := PointFibre.moveAt
      (moves.original.get mix (position index.castSucc)) (moves.original.get mix (position index.succ))
      (program ((zero :: targets)[index.castSucc.val]'index.castSucc.isLt).parameter)
      (program ((zero :: targets)[index.succ.val]'index.succ.isLt).parameter)
      (pointRead index.castSucc) (pointRead index.succ)
      (parameterLower _ ((zero :: targets)[index.castSucc.val]'index.castSucc.isLt).inside)
      (parameterLower _ ((zero :: targets)[index.succ.val]'index.succ.isLt).inside)
      (nodes.get index.castSucc) (nodes.get index.succ) (nodeRead index.castSucc) (nodeRead index.succ)
      positioned.val
    (⟨retained.val, retained.property.trans positioned.property⟩ :
      {value : Move (Fibre.frame (nodes.get index.castSucc)) (Fibre.frame (nodes.get index.succ)) //
        value.matching = original.matching})
  let steps := DependentVector.ofFn (fun index => (certifyStep index).val)
  have stepRead (index : Fin targets.length) :
      (steps.get index).matching = ((moves.horizontal mix (toEdge index)).1).matching := by
    have cached := DependentVector.ofFn_get (fun index => (certifyStep index).val) index
    have stored := congrArg (fun value : Move (Fibre.frame (nodes.get index.castSucc))
      (Fibre.frame (nodes.get index.succ)) => value.matching) cached
    exact stored.trans (certifyStep index).property
  have partMember (index : Fin targets.length) :
      moves.parts.val[(toEdge index).val]'(toEdge index).isLt ∈
        Subdivision.dyadicEdges depth zero ⟨1, by constructor <;> decide⟩ :=
    Eq.mp (congrArg (fun parts : List Subdivision.ParameterEdge =>
      moves.parts.val[(toEdge index).val]'(toEdge index).isLt ∈ parts) moves.parts.property)
      (List.getElem_mem (toEdge index).isLt)
  have ordered (index : Fin targets.length) :
      ((zero :: targets)[index.castSucc.val]'index.castSucc.isLt).parameter ≤
        ((zero :: targets)[index.succ.val]'index.succ.isLt).parameter := by
    have partOrder := (Subdivision.dyadicEdges_between depth zero
      ⟨1, by constructor <;> decide⟩ (by decide) (partMember index)).2.1
    exact Eq.mpr (congrArg₂ (fun left right : Subdivision.Endpoint => left.parameter ≤ right.parameter)
      (readLeft index) (readRight index)) partOrder
  have small (index : Fin targets.length) :
      Preparation.Budget.ImageSmall gridBudget program
        ((zero :: targets)[index.castSucc.val]'index.castSucc.isLt)
        ((zero :: targets)[index.succ.val]'index.succ.isLt) := by
    intro time afterLeft beforeRight
    let left := (zero :: targets)[index.castSucc.val]'index.castSucc.isLt
    let right := (zero :: targets)[index.succ.val]'index.succ.isLt
    let clock : Subdivision.Endpoint :=
      ⟨time, left.inside.1.trans afterLeft, beforeRight.trans right.inside.2⟩
    let part := moves.parts.val[(toEdge index).val]'(toEdge index).isLt
    have partOrder := (Subdivision.dyadicEdges_between depth zero
      ⟨1, by constructor <;> decide⟩ (by decide) (partMember index)).2.1
    have firstInside : part.left.parameter ≤ left.parameter ∧ left.parameter ≤ part.right.parameter :=
      Eq.mpr (congrArg (fun endpoint : Subdivision.Endpoint =>
        part.left.parameter ≤ endpoint.parameter ∧ endpoint.parameter ≤ part.right.parameter) (readLeft index))
        ⟨Fraction.Order.Basic.le_refl _, partOrder⟩
    have variableInside : part.left.parameter ≤ clock.parameter ∧ clock.parameter ≤ part.right.parameter :=
      ⟨(congrArg Subdivision.Endpoint.parameter (readLeft index)).symm.trans_le afterLeft,
        beforeRight.trans_eq (congrArg Subdivision.Endpoint.parameter (readRight index))⟩
    rcases clock_interval moves.original.word mix with ⟨mixPart, mixMember, mixInside⟩
    have paid := cellSmall part mixPart (partMember index) mixMember
      left clock (word.get mix) (word.get mix) firstInside variableInside mixInside mixInside
    exact (congrArg₂ (fun first last : Canonical => normSq (first - last))
      (point_eq left) (point_eq clock)).trans_lt paid
  let actual := Trace.ofMoves gridBudget program parameterLower zero targets nodes steps ordered small
  refine ⟨⟨program, fun _ => rfl⟩, parameterLower, ⟨targets, wordRead⟩, nodes, steps, ⟨actual, ?_⟩⟩
  refine ⟨Trace.ofMoves_targets gridBudget program parameterLower zero targets nodes steps ordered small,
    Trace.ofMoves_endpoint gridBudget program parameterLower zero targets nodes steps ordered small,
    ?_, ?_⟩
  · intro same
    exact Trace.ofMoves_terminal gridBudget program parameterLower zero targets nodes steps ordered small
  · intro label
    have sameWord := OfFn.Basic.ofFn_congr_size countRead
      (fun index => (steps.get index).matching) (fun index => ((moves.horizontal mix index).1).matching)
      (fun index other same => by
        have sameIndex : toEdge index = other := Fin.ext same
        have read := congrArg (fun index => ((moves.horizontal mix index).1).matching) sameIndex
        exact (stepRead index).trans read)
    have folded := congrArg
      (fun entries : List (Fin.Bijection parameterDegree.value parameterDegree.value) =>
        (Fin.Bijection.along id entries).forward label) sameWord
    have rowRead := congrArg (fun value : Fin.Bijection parameterDegree.value parameterDegree.value =>
      value.forward label) (moves.row_value mix)
    exact (Trace.ofMoves_matching gridBudget program parameterLower zero targets nodes steps
      ordered small label).trans (folded.trans rowRead.symm)

/-- Every packed generic row node retains the same original point, payment and whole fibre. -/
theorem prepare_node_data (moves : Moves grid) (mix : Fin moves.original.word.val.length)
    (program : Fraction.Rational → Canonical)
    (point_eq : ∀ clock : Subdivision.Endpoint,
      program clock.parameter = parameterAt clock (moves.original.word.get mix))
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → gridLower ≤ normSq (program time))
    (cellSmall : CellSmall gridBudget depth parameterAt)
    (row : RowTrace moves mix program)
    (same : row = RowTrace.prepare moves mix program point_eq parameterLower cellSmall)
    (index : Fin ((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) :: row.targets).length) :
    (⟨row.program (((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ::
          row.targets)[index.val]'index.isLt).parameter,
      row.parameter_lower _ (((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ::
        row.targets)[index.val]'index.isLt).inside, row.nodes.get index⟩ :
      (parameter : Canonical) × PSigma fun paid : gridLower ≤ normSq parameter =>
        FibreAt gridBudget parameter paid) =
      (moves.original.get mix (RowTrace.originalPosition moves mix row index)).data := by
  cases same
  let actual := RowTrace.prepare moves mix program point_eq parameterLower cellSmall
  let entries := fun index : Fin ((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) :: actual.targets).length =>
    moves.original.get mix (RowTrace.originalPosition (grid := grid) moves mix actual index)
  let values := fun index : Fin ((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) :: actual.targets).length =>
    PointFibre.atValue (entries index)
      (actual.program (((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ::
        actual.targets)[index.val]'index.isLt).parameter)
      (RowTrace.originalPosition_point (grid := grid) moves mix actual point_eq index)
      (actual.parameter_lower _ (((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ::
        actual.targets)[index.val]'index.isLt).inside)
  have cached : (RowTrace.nodes (grid := grid) (moves := moves) (mix := mix) actual).get index = values index := by
    change (DependentVector.ofFn values).get index = values index
    exact DependentVector.ofFn_get values index
  have reading := congrArg (fun value : FibreAt gridBudget
      (actual.program (((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ::
        actual.targets)[index.val]'index.isLt).parameter)
      (actual.parameter_lower _ (((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ::
        actual.targets)[index.val]'index.isLt).inside) =>
      (⟨actual.program (((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ::
          actual.targets)[index.val]'index.isLt).parameter,
        actual.parameter_lower _ (((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ::
          actual.targets)[index.val]'index.isLt).inside, value⟩ :
        (parameter : Canonical) × PSigma fun paid : gridLower ≤ normSq parameter =>
          FibreAt gridBudget parameter paid)) cached
  exact reading.trans (PointFibre.atValue_pack (entries index) _ _ _)

/-- The generic row starts at the complete supplied moving left column at the same clock. -/
theorem prepare_source_data (moves : Moves grid) (mix : Fin moves.original.word.val.length)
    (program : Fraction.Rational → Canonical)
    (point_eq : ∀ clock : Subdivision.Endpoint,
      program clock.parameter = parameterAt clock (moves.original.word.get mix))
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → gridLower ≤ normSq (program time))
    (cellSmall : CellSmall gridBudget depth parameterAt)
    (row : RowTrace moves mix program)
    (same : row = RowTrace.prepare moves mix program point_eq parameterLower cellSmall) :
    (⟨row.program 0, row.parameter_lower 0 (by constructor <;> decide),
      row.nodes.get ⟨0, Nat.zero_lt_succ row.targets.length⟩⟩ :
      (parameter : Canonical) × PSigma fun paid : gridLower ≤ normSq parameter =>
        FibreAt gridBudget parameter paid) = (firstColumn moves.original.word mix).data := by
  have value := prepare_node_data moves mix program point_eq parameterLower cellSmall row same
    ⟨0, Nat.zero_lt_succ row.targets.length⟩
  have positioned := congrArg (fun index => (moves.original.get mix index).data)
    (RowTrace.originalPosition_first moves mix row)
  have original := congrArg (fun entry => entry.data) (moves.original.left_eq mix)
  have transported := PointFibre.data_transport (moves.original.left_point mix)
    (moves.original.get mix moves.original.word.first)
  exact value.trans (positioned.trans (transported.symm.trans original))

/-- The generic row ends in the complete supplied moving right column at the same clock. -/
theorem prepare_terminal_data (moves : Moves grid) (mix : Fin moves.original.word.val.length)
    (program : Fraction.Rational → Canonical)
    (point_eq : ∀ clock : Subdivision.Endpoint,
      program clock.parameter = parameterAt clock (moves.original.word.get mix))
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 → gridLower ≤ normSq (program time))
    (cellSmall : CellSmall gridBudget depth parameterAt)
    (row : RowTrace moves mix program)
    (same : row = RowTrace.prepare moves mix program point_eq parameterLower cellSmall) :
    let trace := row.actual
    (⟨row.program trace.endpoint.parameter, row.parameter_lower trace.endpoint.parameter trace.endpoint.inside,
      trace.lastFibre⟩ : (parameter : Canonical) ×
      PSigma fun paid : gridLower ≤ normSq parameter => FibreAt gridBudget parameter paid) =
        (lastColumn moves.original.word mix).data := by
  let trace := row.actual
  let finalEndpoint := Subdivision.finalTarget ⟨0, by constructor <;> decide⟩ row.targets
  have actual := Trace.fibreAt_data gridBudget row.program row.parameter_lower trace finalEndpoint row.endpoint
  have terminal := congrArg (fun fibre : Fibre gridBudget row.program row.parameter_lower finalEndpoint =>
    (⟨row.program finalEndpoint.parameter, row.parameter_lower finalEndpoint.parameter finalEndpoint.inside, fibre⟩ :
      (parameter : Canonical) × PSigma fun paid : gridLower ≤ normSq parameter =>
        FibreAt gridBudget parameter paid)) row.terminal
  have finalNode := TargetFibres.final_data gridBudget row.program row.parameter_lower
    ⟨0, by constructor <;> decide⟩ row.targets row.nodes
  have value := prepare_node_data moves mix program point_eq parameterLower cellSmall row same
    (Fin.last row.targets.length)
  have positioned := congrArg (fun index => (moves.original.get mix index).data)
    (RowTrace.originalPosition_last moves mix row)
  have original := congrArg (fun entry => entry.data) (moves.original.right_eq mix)
  have transported := PointFibre.data_transport (moves.original.right_point mix)
    (moves.original.get mix moves.original.word.last)
  exact actual.symm.trans (terminal.trans
    (finalNode.trans (value.trans (positioned.trans (transported.symm.trans original)))))

end RowTrace

/-- The original reciprocal-chord row is the same RowTrace family at its actual total chord program. -/
abbrev RowTrace.Fixed {payment : HomotopyPayment sampling parameterDegree} {edge : Subdivision.ParameterEdge}
    {first : PointFibre payment.budget ((occurrences.get source).point edge.left.parameter)⁻¹}
    {last : PointFibre payment.budget ((occurrences.get source).point edge.right.parameter)⁻¹}
    {grid : FibreGrid.Fixed payment edge first last} (moves : Moves grid)
    (mix : Fin moves.original.word.val.length) : Type 2 :=
  RowTrace moves mix (fun time => (occurrences.get source).reciprocalChord edge time
    (moves.original.word.get mix).parameter)

section ChordRows

variable {payment : HomotopyPayment sampling parameterDegree} {edge : Subdivision.ParameterEdge}
  {first : PointFibre payment.budget ((occurrences.get source).point edge.left.parameter)⁻¹}
  {last : PointFibre payment.budget ((occurrences.get source).point edge.right.parameter)⁻¹}

variable {fixedGrid : FibreGrid.Fixed payment edge first last}

/-- Pack the original reciprocal-chord row with its same total program and paid clock word. -/
def prepareRowTrace (moves : Moves fixedGrid) (mix : Fin moves.original.word.val.length)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (baseMember : edge ∈ Subdivision.dyadicEdges payment.clocks.stage
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) : RowTrace.Fixed moves mix := by
  let occurrence := occurrences.get source
  let word := moves.original.word
  let mixClock := (word.get mix).parameter
  let parameterAt := fun time => occurrence.reciprocalChord edge time mixClock
  have parameterLower (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
      sampling.floor.val / 4 ≤ normSq (parameterAt time) :=
    (reciprocal_chord_homotopy_bounds occurrences source lower upper lower_eq upper_eq sampling
      payment.clocks.stage payment.clocks.lower edge baseMember time mixClock inside (word.get mix).inside).1
  have cellSmall : CellSmall payment.budget payment.clocks.stage
      (fun time mix => occurrence.reciprocalChord edge time.parameter mix.parameter) :=
    payment.cell_small lower_eq upper_eq payment.clocks.stage edge baseMember
      payment.clocks.stage (Nat.le_refl _)
  exact RowTrace.prepare moves mix parameterAt (fun _ => rfl) parameterLower cellSmall

/-- The actual row producer retains each same original Grid point, bound and whole prepared fibre.

The row is passed as a retained value with its factory identity. Its finite
position and scalar reading laws determine the original cached entry;
only the original dependent-vector ofFn readback and original atValue
transport law are used. No owner identity follows from word length or
matching alone, and no numerical cache is rebuilt by this readback.
-/
theorem prepareRowTrace_node_data (moves : Moves fixedGrid) (mix : Fin moves.original.word.val.length)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (baseMember : edge ∈ Subdivision.dyadicEdges payment.clocks.stage
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (row : RowTrace.Fixed moves mix) (same : row = prepareRowTrace moves mix lower_eq upper_eq baseMember)
    (index : Fin ((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) :: row.targets).length) :
    (⟨row.program (((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ::
          row.targets)[index.val]'index.isLt).parameter,
      row.parameter_lower _ (((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ::
        row.targets)[index.val]'index.isLt).inside,
      (RowTrace.nodes (grid := fixedGrid) (moves := moves) (mix := mix) row).get index⟩ :
      (parameter : Canonical) × PSigma fun paid : sampling.floor.val / 4 ≤ normSq parameter =>
        FibreAt payment.budget parameter paid) =
      (moves.original.get mix (RowTrace.originalPosition moves mix row index)).data := by
  cases same
  let actual := prepareRowTrace moves mix lower_eq upper_eq baseMember
  let entries := fun index : Fin ((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) :: actual.targets).length =>
    moves.original.get mix (RowTrace.originalPosition (grid := fixedGrid) moves mix actual index)
  let values := fun index : Fin ((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) :: actual.targets).length =>
    PointFibre.atValue (entries index)
      (actual.program (((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ::
        actual.targets)[index.val]'index.isLt).parameter)
      (RowTrace.originalPosition_point (grid := fixedGrid) moves mix actual (fun _ => rfl) index)
      (actual.parameter_lower _ (((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ::
        actual.targets)[index.val]'index.isLt).inside)
  have cached : (RowTrace.nodes (grid := fixedGrid) (moves := moves) (mix := mix) actual).get index = values index := by
    change (DependentVector.ofFn values).get index = values index
    exact DependentVector.ofFn_get values index
  have reading := congrArg (fun value : FibreAt payment.budget
      (actual.program (((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ::
        actual.targets)[index.val]'index.isLt).parameter)
      (actual.parameter_lower _ (((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ::
        actual.targets)[index.val]'index.isLt).inside) =>
      (⟨actual.program (((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ::
          actual.targets)[index.val]'index.isLt).parameter,
        actual.parameter_lower _ (((⟨0, by constructor <;> decide⟩ : Subdivision.Endpoint) ::
          actual.targets)[index.val]'index.isLt).inside, value⟩ :
        (parameter : Canonical) × PSigma fun paid : sampling.floor.val / 4 ≤ normSq parameter =>
          FibreAt payment.budget parameter paid)) cached
  exact reading.trans (PointFibre.atValue_pack (entries index) _ _ _)

/-- The actual row producer retains the same supplied source point, bound and complete original prepared fibre.

The bounded first-position identity and original Grid.first_eq transport
both original input owners. A shared coordinate value is not used to choose
an independently prepared endpoint or to deduplicate the original bank.
-/
theorem prepareRowTrace_source_data (moves : Moves fixedGrid) (mix : Fin moves.original.word.val.length)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (baseMember : edge ∈ Subdivision.dyadicEdges payment.clocks.stage
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (row : RowTrace.Fixed moves mix) (same : row = prepareRowTrace moves mix lower_eq upper_eq baseMember) :
    (⟨row.program 0, row.parameter_lower 0 (by constructor <;> decide),
      (RowTrace.nodes (grid := fixedGrid) (moves := moves) (mix := mix) row).get
        ⟨0, Nat.zero_lt_succ row.targets.length⟩⟩ :
      (parameter : Canonical) × PSigma fun paid : sampling.floor.val / 4 ≤ normSq parameter =>
        FibreAt payment.budget parameter paid) = first.data := by
  have value := prepareRowTrace_node_data moves mix lower_eq upper_eq baseMember row same
    ⟨0, Nat.zero_lt_succ row.targets.length⟩
  have position := RowTrace.originalPosition_first (grid := fixedGrid) moves mix row
  have positioned := congrArg (fun index => (moves.original.get mix index).data) position
  have original := congrArg
    (fun entry : PointFibre payment.budget ((occurrences.get source).point edge.left.parameter)⁻¹ => entry.data)
    (moves.original.first_eq (payment := payment) mix)
  have transported := PointFibre.data_transport (moves.original.first_point (payment := payment) mix)
    (moves.original.get mix moves.original.word.first)
  exact value.trans (positioned.trans (transported.symm.trans original))

/-- The actual row producer's complete terminal value is the same supplied original target endpoint fibre.

The original packed-trace terminal readback, original final bounded-vector
entry and Grid.last_eq retain the complete target owner. This remains
separate from the supplied source owner even if the two point values agree.
-/
theorem prepareRowTrace_terminal_data (moves : Moves fixedGrid) (mix : Fin moves.original.word.val.length)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (baseMember : edge ∈ Subdivision.dyadicEdges payment.clocks.stage
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (row : RowTrace.Fixed moves mix) (same : row = prepareRowTrace moves mix lower_eq upper_eq baseMember) :
    let trace := RowTrace.actual (grid := fixedGrid) (moves := moves) (mix := mix) row
    (⟨row.program trace.endpoint.parameter, row.parameter_lower trace.endpoint.parameter trace.endpoint.inside,
      trace.lastFibre⟩ : (parameter : Canonical) ×
      PSigma fun paid : sampling.floor.val / 4 ≤ normSq parameter => FibreAt payment.budget parameter paid) =
        last.data := by
  let trace := RowTrace.actual (grid := fixedGrid) (moves := moves) (mix := mix) row
  let finalEndpoint := Subdivision.finalTarget ⟨0, by constructor <;> decide⟩ row.targets
  have actual := Trace.fibreAt_data payment.budget row.program row.parameter_lower trace finalEndpoint
    (RowTrace.endpoint (grid := fixedGrid) (moves := moves) (mix := mix) row)
  have terminal := congrArg (fun fibre : Fibre payment.budget row.program row.parameter_lower finalEndpoint =>
    (⟨row.program finalEndpoint.parameter, row.parameter_lower finalEndpoint.parameter finalEndpoint.inside, fibre⟩ :
      (parameter : Canonical) × PSigma fun paid : sampling.floor.val / 4 ≤ normSq parameter =>
        FibreAt payment.budget parameter paid))
      (RowTrace.terminal (grid := fixedGrid) (moves := moves) (mix := mix) row)
  have finalNode := TargetFibres.final_data payment.budget row.program row.parameter_lower
    ⟨0, by constructor <;> decide⟩ row.targets (RowTrace.nodes (grid := fixedGrid) (moves := moves) (mix := mix) row)
  have value := prepareRowTrace_node_data moves mix lower_eq upper_eq baseMember row same (Fin.last row.targets.length)
  have position := RowTrace.originalPosition_last (grid := fixedGrid) moves mix row
  have positioned := congrArg (fun index => (moves.original.get mix index).data) position
  have original := congrArg
    (fun entry : PointFibre payment.budget ((occurrences.get source).point edge.right.parameter)⁻¹ => entry.data)
    (moves.original.last_eq (payment := payment) mix)
  have transported := PointFibre.data_transport (moves.original.last_point (payment := payment) mix)
    (moves.original.get mix moves.original.word.last)
  exact actual.symm.trans (terminal.trans
    (finalNode.trans (value.trans (positioned.trans (transported.symm.trans original)))))

/-- The two actual endpoint-clock row values of one original retained homotopy grid.

The exact subtype view keeps both original producer identities and their
pointwise action agreement. Its proof fields remain propositions inside
the row subtypes, rather than a proposition used as a product carrier.
-/
@[expose] def EndpointRows (moves : Moves fixedGrid)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (baseMember : edge ∈ Subdivision.dyadicEdges payment.clocks.stage
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) : Type 2 :=
  (sourceRow : {value : RowTrace.Fixed moves moves.original.word.first //
    value = prepareRowTrace moves moves.original.word.first lower_eq upper_eq baseMember}) ×
  {chordRow : RowTrace.Fixed moves moves.original.word.last //
    chordRow = prepareRowTrace moves moves.original.word.last lower_eq upper_eq baseMember ∧
    ∀ index, sourceRow.val.actual.matching.forward index = chordRow.actual.matching.forward index}

/-- Retain both actual endpoint rows from the same cached grid and Moves once.

The original first-row and last-row constructors run in their same order.
The cached grid's row-cancellation theorem identifies their complete
positive actions without another Move or root preparation.
-/
def prepareEndpointRows (moves : Moves fixedGrid)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (baseMember : edge ∈ Subdivision.dyadicEdges payment.clocks.stage
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩) :
    EndpointRows moves lower_eq upper_eq baseMember := by
  let sourceRow := prepareRowTrace moves moves.original.word.first lower_eq upper_eq baseMember
  let chordRow := prepareRowTrace moves moves.original.word.last lower_eq upper_eq baseMember
  have matching (index : Fin parameterDegree.value) :
      sourceRow.actual.matching.forward index = chordRow.actual.matching.forward index :=
    (sourceRow.matching index).trans ((moves.row_eq (payment := payment) index).trans (chordRow.matching index).symm)
  exact ⟨⟨sourceRow, rfl⟩, chordRow, rfl, matching⟩

end ChordRows

end Moves

end FibreGrid

end ReciprocalChordSampling.HomotopyPayment

namespace ReciprocalReflection

open ReciprocalChordSampling.HomotopyPayment
open ReciprocalChordSampling.HomotopyPayment.FibreGrid
open ClearSheetContinuation (Subdivision)
open Preparation.Budget (FibreAt)
open Purelib.Geometry.Rational.Affine
open Purelib.Data.Gaussian.Scale (scale)

variable {occurrences : saved.SourceOccurrences} {parameterDegree : Nat.Positive.RootDegree}

/-- The actual native source position of one original bounded perimeter key. -/
abbrev sourceAt (index : Fin saved.keys.length) : Fin saved.positions.length :=
  Fin.cast saved.positions_length.symm index

/-- The same next-source column viewed at the original preceding source's target clock. -/
def targetColumn (entry : ReciprocalReflection occurrences) (index : Fin saved.keys.length)
    {budget : Preparation.Budget entry.floor entry.ceiling parameterDegree} {depth : Nat}
    (column : Column budget depth (fun mix => entry.point
      (sourceAt (Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index)) 0 mix.parameter)) :
    Column budget depth (fun mix => entry.point (sourceAt index) 1 mix.parameter) :=
  Column.atParameters column _ (fun mix => (entry.cyclic index mix.parameter).symm)

/-- The target-column view retains each complete original successor-column fibre. -/
theorem targetColumn_data (entry : ReciprocalReflection occurrences) (index : Fin saved.keys.length)
    {budget : Preparation.Budget entry.floor entry.ceiling parameterDegree} {depth : Nat}
    (column : Column budget depth (fun mix => entry.point
      (sourceAt (Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index)) 0 mix.parameter))
    (word : ClockWord depth) (mix : Fin word.val.length) :
    HEq (entry.targetColumn index column word mix) (column word mix) :=
  Column.atParameters_data column (fun clock => entry.point (sourceAt index) 1 clock.parameter)
    (fun clock => (entry.cyclic index clock.parameter).symm) word mix

/-- The target-side view retains both directed moves of the same next-source boundary vector. -/
def targetMoves (entry : ReciprocalReflection occurrences) (index : Fin saved.keys.length)
    {budget : Preparation.Budget entry.floor entry.ceiling parameterDegree} {depth : Nat}
    (word : ClockWord depth) (parts : FibreGrid.ClockEdges depth)
    (column : Column budget depth (fun mix => entry.point
      (sourceAt (Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index)) 0 mix.parameter))
    (moves : FibreGrid.ColumnMoves word parts _ column) :
    {value : FibreGrid.ColumnMoves word parts _ (entry.targetColumn index column) // ∀ edge,
      (value.get edge).1.matching = (moves.get edge).1.matching ∧
      (value.get edge).2.matching = (moves.get edge).2.matching} :=
  FibreGrid.ColumnMoves.atParameters word parts _ _ column
    (fun mix => (entry.cyclic index mix.parameter).symm) moves

/-- One actual scalar boundary column and its already materialized complete fibre vector.

The first fibre is supplied as a value. The cyclic base column retains
that same whole fibre at every clock, whereas every other column uses the
original finite column producer. No later lookup prepares a fibre.
-/
@[expose] def CachedColumn (entry : ReciprocalReflection occurrences)
    (index : Fin saved.keys.length) (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree)
    {depth : Nat} (word : ClockWord depth)
    (physical : {value : Canonical // value = (occurrences.get (sourceAt index)).point 0})
    (first : PointFibre budget (((occurrences.get (sourceAt index)).point 0)⁻¹)) : Type 2 :=
  (scalar : {actual : ReciprocalRadial.Reflection physical.val entry.reciprocal //
    physical.val = (occurrences.get (sourceAt index)).point 0 ∧ actual.1.val = first.point}) ×
    {values : DependentVector fun mix : Fin word.val.length =>
      PointFibre budget (scalar.val.point (word.get mix).parameter) //
      HEq (values.get word.first) first ∧
        (index.val = 0 → ∀ mix, HEq (values.get mix) first)}

/-- Materialize the same scalar column and all its bounded fibre values once.

Only the actual zero native position takes the fixed global-base branch.
That branch retags the supplied complete fibre without a frame producer;
all other positions invoke the original column producer once.
-/
def prepareCachedColumn (entry : ReciprocalReflection occurrences)
    (index : Fin saved.keys.length) (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree)
    {depth : Nat} (word : ClockWord depth)
    (physical : {value : Canonical // value = (occurrences.get (sourceAt index)).point 0})
    (first : PointFibre budget (((occurrences.get (sourceAt index)).point 0)⁻¹)) :
    CachedColumn entry index budget word physical first := by
  let inverse := first.point
  have inverseRead : inverse = physical.val⁻¹ :=
    first.point_eq.trans (congrArg (fun point : Canonical => point⁻¹) physical.property.symm)
  let scalar := entry.prepareColumn (sourceAt index) ⟨0, by constructor <;> decide⟩
    physical.val inverse physical.property inverseRead
  if atBase : index.val = 0 then
    have sourceRead : sourceAt index = occurrences.firstSource := Fin.ext atBase
    have fixed (mix : Subdivision.Endpoint) :
        scalar.val.point mix.parameter = ((occurrences.get (sourceAt index)).point 0)⁻¹ :=
      (entry.column_point (sourceAt index) ⟨0, by constructor <;> decide⟩ scalar mix.parameter).trans
        ((congrArg (fun source => entry.point source 0 mix.parameter) sourceRead).trans
          ((entry.base_fixed mix.parameter).trans
            (congrArg (fun point : Canonical => point⁻¹)
              (entry.base_eq.trans (congrArg (fun source => (occurrences.get source).point 0) sourceRead.symm)))))
    let constant := Column.constant (depth := depth)
      (fun mix : Subdivision.Endpoint => scalar.val.point mix.parameter) first fixed
    let values := DependentVector.ofFn fun mix : Fin word.val.length => constant word mix
    have whole (mix : Fin word.val.length) : HEq (values.get mix) first :=
      (heq_of_eq (DependentVector.ofFn_get _ mix)).trans
        (Column.constant_data _ first fixed word mix)
    exact ⟨scalar, values, whole word.first, fun _ => whole⟩
  else
    let actualFirst : PointFibre budget inverse :=
      Eq.mp (congrArg (fun point : Canonical => PointFibre budget point) first.point_eq.symm) first
    let values := entry.prepareFibreColumn (sourceAt index) ⟨0, by constructor <;> decide⟩
      scalar budget word actualFirst
    have firstRead : HEq actualFirst first := cast_heq _ first
    exact ⟨scalar, values.val, values.property.trans firstRead, fun impossible => (atBase impossible).elim⟩

namespace CachedColumn

variable {entry : ReciprocalReflection occurrences} {index : Fin saved.keys.length}
  {budget : Preparation.Budget entry.floor entry.ceiling parameterDegree} {depth : Nat}
  {word : ClockWord depth}
  {physical : {value : Canonical // value = (occurrences.get (sourceAt index)).point 0}}
  {first : PointFibre budget (((occurrences.get (sourceAt index)).point 0)⁻¹)}

/-- Read the stored vector through the same scalar-column and original clock indices. -/
def column (cache : CachedColumn entry index budget word physical first) :
    Column budget depth (fun mix => entry.point (sourceAt index) 0 mix.parameter) :=
  entry.fibreColumn (sourceAt index) ⟨0, by constructor <;> decide⟩ cache.1 word cache.2.val

/-- The actual zero native column retains the same whole supplied base fibre at every original clock. -/
theorem base_data (cache : CachedColumn entry index budget word physical first)
    (atBase : index.val = 0) (mix : Fin word.val.length) : HEq (cache.column word mix) first := by
  exact (entry.fibreColumn_data (sourceAt index) ⟨0, by constructor <;> decide⟩
    cache.1 word cache.2.val mix).trans (cache.2.property.2 atBase mix)

end CachedColumn

set_option genInjectivity false in
/-- One original packed row with its whole supplied source and target column values. -/
structure OwnedRow {entry : ReciprocalReflection occurrences}
    {budget : Preparation.Budget entry.floor entry.ceiling parameterDegree} {depth : Nat}
    {source : Fin saved.positions.length}
    {first : Column budget depth (fun mix => entry.point source 0 mix.parameter)}
    {last : Column budget depth (fun mix => entry.point source 1 mix.parameter)}
    {grid : FibreGrid budget depth (fun time mix => entry.point source time.parameter mix.parameter) first last}
    (moves : FibreGrid.Moves grid) (mix : Fin moves.original.word.val.length)
    (program : Fraction.Rational → Canonical) : Type 2 where
  /-- The retained packed row trace for this original clock row. -/
  val : Moves.RowTrace moves mix program
  /-- Both source and terminal row nodes match the supplied source and target column fibre data. -/
  property :
    (⟨val.program 0, val.parameter_lower 0 (by constructor <;> decide), val.nodes.get 0⟩ :
      (parameter : Canonical) × PSigma fun paid : entry.floor ≤ normSq parameter =>
        FibreAt budget parameter paid) = (first moves.original.word mix).data ∧
    (⟨val.program val.actual.endpoint.parameter,
      val.parameter_lower val.actual.endpoint.parameter val.actual.endpoint.inside, val.actual.lastFibre⟩ :
      (parameter : Canonical) × PSigma fun paid : entry.floor ≤ normSq parameter =>
        FibreAt budget parameter paid) = (last moves.original.word mix).data

/-- The same two original row caches and complete endpoint owners of one reflected source rectangle. -/
@[expose] def RowPair (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    {budget : Preparation.Budget entry.floor entry.ceiling parameterDegree} {depth : Nat}
    {first : Column budget depth (fun mix => entry.point source 0 mix.parameter)}
    {last : Column budget depth (fun mix => entry.point source 1 mix.parameter)}
    {grid : FibreGrid budget depth (fun time mix => entry.point source time.parameter mix.parameter) first last}
    (moves : FibreGrid.Moves grid) : Type 2 :=
  (_bottom : OwnedRow (entry := entry) moves moves.original.word.first
    (fun time => ((occurrences.get source).point time)⁻¹)) ×
    OwnedRow (entry := entry) moves moves.original.word.last
      (fun time => scale entry.reciprocal (Gaussian.Basic.conj ((occurrences.get source).point time)))

/-- Pack both actual radial endpoint rows from the same grid and Move caches, in source-then-target order. -/
def prepareRowPair (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    (reciprocalScale : Fraction.Rational)
    (scaleRead : reciprocalScale = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq ((occurrences.get source).key.2 - (occurrences.get source).key.1))
    (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree) {initial : Nat}
    (clocks : Search.Selection (entry.clockCoefficient source reciprocalScale) initial budget.bound)
    {depth : Nat} (later : clocks.stage ≤ depth)
    {first : Column budget depth (fun mix => entry.point source 0 mix.parameter)}
    {last : Column budget depth (fun mix => entry.point source 1 mix.parameter)}
    {grid : FibreGrid budget depth (fun time mix => entry.point source time.parameter mix.parameter) first last}
    (moves : FibreGrid.Moves grid) : RowPair entry source moves := by
  let sourceProgram := fun time => ((occurrences.get source).point time)⁻¹
  let targetProgram := fun time => scale entry.reciprocal (Gaussian.Basic.conj ((occurrences.get source).point time))
  have sourcePoint (time : Subdivision.Endpoint) : sourceProgram time.parameter =
      entry.point source time.parameter (moves.original.word.get moves.original.word.first).parameter :=
    (entry.source source time.parameter).symm.trans
      (congrArg (fun mix : Subdivision.Endpoint => entry.point source time.parameter mix.parameter)
        moves.original.word.get_first.symm)
  have targetPoint (time : Subdivision.Endpoint) : targetProgram time.parameter =
      entry.point source time.parameter (moves.original.word.get moves.original.word.last).parameter :=
    (entry.target source time.parameter).symm.trans
      (congrArg (fun mix : Subdivision.Endpoint => entry.point source time.parameter mix.parameter)
        moves.original.word.get_last.symm)
  have sourceLower (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
      entry.floor ≤ normSq (sourceProgram time) :=
    (entry.bounds source inside (by constructor <;> decide)).1.trans_eq
      (congrArg normSq (entry.source source time))
  have targetLower (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
      entry.floor ≤ normSq (targetProgram time) :=
    (entry.bounds source inside (by constructor <;> decide)).1.trans_eq
      (congrArg normSq (entry.target source time))
  have cellSmall := entry.cell_small source reciprocalScale scaleRead budget clocks depth later
  let bottom := Moves.RowTrace.prepare moves moves.original.word.first
    sourceProgram sourcePoint sourceLower cellSmall
  let top := Moves.RowTrace.prepare moves moves.original.word.last
    targetProgram targetPoint targetLower cellSmall
  have sourceOwned := Moves.RowTrace.prepare_source_data moves moves.original.word.first
    sourceProgram sourcePoint sourceLower cellSmall bottom rfl
  have targetOwned := Moves.RowTrace.prepare_terminal_data moves moves.original.word.first
    sourceProgram sourcePoint sourceLower cellSmall bottom rfl
  have topSourceOwned := Moves.RowTrace.prepare_source_data moves moves.original.word.last
    targetProgram targetPoint targetLower cellSmall top rfl
  have topTargetOwned := Moves.RowTrace.prepare_terminal_data moves moves.original.word.last
    targetProgram targetPoint targetLower cellSmall top rfl
  exact ⟨⟨bottom, sourceOwned, targetOwned⟩, top, topSourceOwned, topTargetOwned⟩

namespace RowPair

variable {entry : ReciprocalReflection occurrences} {source : Fin saved.positions.length}
  {budget : Preparation.Budget entry.floor entry.ceiling parameterDegree} {depth : Nat}
  {first : Column budget depth (fun mix => entry.point source 0 mix.parameter)}
  {last : Column budget depth (fun mix => entry.point source 1 mix.parameter)}
  {grid : FibreGrid budget depth (fun time mix => entry.point source time.parameter mix.parameter) first last}
  {moves : FibreGrid.Moves grid}

/-- The same cached target row has the conjugated normalized source program at every original path clock.

The target RowTrace supplies its own retained total program. Its original
program readback and the same fixed-anchor reflection law identify that
program without preparing a fibre, Move, trace or numerical point again.
-/
theorem target_normalized (rows : RowPair entry source moves) (time : Fraction.Rational) :
    rows.2.val.program time * entry.base =
      Gaussian.Basic.conj ((occurrences.get source).point time * entry.base⁻¹) :=
  (congrArg (· * entry.base) (rows.2.val.program_eq time)).trans
    ((congrArg (· * entry.base) (entry.target source time).symm).trans
      (entry.target_normalized source time))

end RowPair

/-- One source grid over the complete shared native columns and their original cyclic successor. -/
@[expose] def SourceGrid (entry : ReciprocalReflection occurrences)
    (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree) {depth : Nat}
    (columns : DependentVector fun index : Fin saved.keys.length =>
      Column budget depth (fun mix => entry.point (sourceAt index) 0 mix.parameter))
    (index : Fin saved.keys.length) : Type 3 :=
  FibreGrid budget depth (fun time mix => entry.point (sourceAt index) time.parameter mix.parameter)
    (columns.get index)
    (entry.targetColumn index (columns.get (Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index)))

/-- Both positive boundary actions of an actual source grid come from its retained whole column-move vectors. -/
@[expose] def SourceMoves (entry : ReciprocalReflection occurrences)
    (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree) {depth : Nat}
    (word : ClockWord depth) (parts : FibreGrid.ClockEdges depth)
    (columns : DependentVector fun index : Fin saved.keys.length =>
      Column budget depth (fun mix => entry.point (sourceAt index) 0 mix.parameter))
    (columnMoves : DependentVector fun index : Fin saved.keys.length =>
      FibreGrid.ColumnMoves word parts _ (columns.get index))
    (index : Fin saved.keys.length) (grid : SourceGrid entry budget columns index) : Type 3 :=
  {moves : FibreGrid.Moves grid //
    (∀ label, (moves.column moves.original.word.first).forward label =
      (FibreGrid.ColumnMoves.matching word parts (columnMoves.get index)).forward label) ∧
    (∀ label, (moves.column moves.original.word.last).forward label =
      (FibreGrid.ColumnMoves.matching word parts
        (columnMoves.get (Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index))).forward label)}

set_option genInjectivity false in
/-- One actual reflected-perimeter calculation with all source columns, Moves and row traces retained once.

The original q and chord stages enter only as supplied retained scalar
requirements. New radial Selections choose their own budget and common
refinement depth. Adjacent source grids share the complete same column
vectors and both directed Move values, including the cyclic base column.
-/
structure Perimeter (entry : ReciprocalReflection occurrences)
    (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree)
    (scales : DependentVector fun index : Fin saved.keys.length =>
      {value : Fraction.Rational // value = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
        normSq ((occurrences.get (sourceAt index)).key.2 - (occurrences.get (sourceAt index)).key.1)})
    (required : DependentVector fun _ : Fin saved.keys.length => Nat)
    (physical : DependentVector fun index : Fin saved.keys.length =>
      {value : Canonical // value = (occurrences.get (sourceAt index)).point 0})
    (first : DependentVector fun index : Fin saved.keys.length =>
      PointFibre budget (((occurrences.get (sourceAt index)).point 0)⁻¹)) (initial : Nat) : Type 4 where
  /-- The retained radial clock selections for every source occurrence. -/
  clocks : DependentVector fun index : Fin saved.keys.length =>
    Search.Selection (entry.clockCoefficient (sourceAt index) (scales.get index).val) initial budget.bound
  /-- The retained common refinement depth dominating both clock and required stages. -/
  depthData : {value : Nat // ∀ index, (clocks.get index).stage ≤ value ∧ required.get index ≤ value}
  /-- The retained radial clock endpoint word at the common depth. -/
  wordData : ClockWord depthData.val
  /-- The retained ordered radial edge-occurrence vector at the common depth. -/
  partsData : FibreGrid.ClockEdges depthData.val
  /-- The retained scalar columns and complete materialized fibre vectors. -/
  cachedData : DependentVector fun index : Fin saved.keys.length =>
    CachedColumn entry index budget wordData (physical.get index) (first.get index)
  /-- The retained column views equal to each cached column. -/
  columnsData : {values : DependentVector fun index : Fin saved.keys.length =>
      Column budget depthData.val (fun mix => entry.point (sourceAt index) 0 mix.parameter) //
    ∀ index, values.get index = (cachedData.get index).column}
  /-- The retained boundary move-pair vectors along every column. -/
  columnMovesData : DependentVector fun index : Fin saved.keys.length =>
    FibreGrid.ColumnMoves wordData partsData _ (columnsData.val.get index)
  /-- The retained source grids over the cyclically shared columns. -/
  gridsData : DependentVector fun index : Fin saved.keys.length =>
    {value : SourceGrid entry budget columnsData.val index // value.word = wordData}
  /-- The retained grid moves and boundary-action readbacks for every source. -/
  movesData : DependentVector fun index : Fin saved.keys.length =>
    SourceMoves entry budget wordData partsData columnsData.val columnMovesData index (gridsData.get index).val
  /-- The retained source and reflected endpoint row traces in original source order. -/
  rowsData : DependentVector fun index : Fin saved.keys.length =>
    RowPair entry (sourceAt index) (movesData.get index).val

/-- Prepare all radial columns and source rows in original source order from supplied original endpoint frames.

Every new scalar Selection, column vector, grid, Move bank and row trace
is bound before downstream folds. No q/chord cache, word or stopping
request is changed, and no construction is placed inside a later query.
-/
def preparePerimeter (entry : ReciprocalReflection occurrences)
    (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree)
    (scales : DependentVector fun index : Fin saved.keys.length =>
      {value : Fraction.Rational // value = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
        normSq ((occurrences.get (sourceAt index)).key.2 - (occurrences.get (sourceAt index)).key.1)})
    (required : DependentVector fun _ : Fin saved.keys.length => Nat)
    (physical : DependentVector fun index : Fin saved.keys.length =>
      {value : Canonical // value = (occurrences.get (sourceAt index)).point 0})
    (first : DependentVector fun index : Fin saved.keys.length =>
      PointFibre budget (((occurrences.get (sourceAt index)).point 0)⁻¹)) (initial : Nat) :
    Perimeter entry budget scales required physical first initial := by
  let clocks := DependentVector.ofFn fun index : Fin saved.keys.length =>
    entry.prepareClocks (sourceAt index) (scales.get index).val (scales.get index).property budget initial
  let clockMaximum := clocks.maximum (fun _ value => value.stage)
  let requiredMaximum := required.maximum (fun _ value => value)
  let depth := Nat.max clockMaximum requiredMaximum
  have clockLater (index : Fin saved.keys.length) : (clocks.get index).stage ≤ depth :=
    (DependentVector.get_le_maximum (fun _ value => value.stage) clocks index).trans
      (Nat.Order.le_max_left clockMaximum requiredMaximum)
  have requiredLater (index : Fin saved.keys.length) : required.get index ≤ depth :=
    (DependentVector.get_le_maximum (fun _ value => value) required index).trans
      (Nat.Order.le_max_right clockMaximum requiredMaximum)
  let word := Subdivision.EndpointWord.build depth
    ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩
  let parts : FibreGrid.ClockEdges depth :=
    ⟨Subdivision.dyadicEdges depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩, rfl⟩
  let cached := DependentVector.ofFn fun index : Fin saved.keys.length =>
    entry.prepareCachedColumn index budget word (physical.get index) (first.get index)
  let columns := DependentVector.ofFn fun index : Fin saved.keys.length => (cached.get index).column
  have columnRead (index : Fin saved.keys.length) : columns.get index = (cached.get index).column :=
    DependentVector.ofFn_get _ index
  let columnMoves := DependentVector.ofFn fun index : Fin saved.keys.length =>
    entry.prepareBoundaryMoves (sourceAt index) (scales.get index).val (scales.get index).property
      budget (clocks.get index) (clockLater index) word parts false (columns.get index)
  let grids := DependentVector.ofFn fun index : Fin saved.keys.length =>
    let left := columns.get index
    let right := entry.targetColumn index
      (columns.get (Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index))
    let grid := entry.prepareGrid (sourceAt index) budget word left right
    (⟨grid, entry.prepareGrid_word (sourceAt index) budget word left right⟩ :
      {value : SourceGrid entry budget columns index // value.word = word})
  let prepareSource := fun index : Fin saved.keys.length => by
    let next := Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index
    let grid := (grids.get index).val
    have wordRead : word = grid.word := (grids.get index).property.symm
    let right := entry.targetMoves index word parts (columns.get next) (columnMoves.get next)
    let leftMoves := FibreGrid.ColumnMoves.atWord wordRead parts _ _ (columnMoves.get index)
    let rightMoves := FibreGrid.ColumnMoves.atWord wordRead parts _ _ right.val
    have small := entry.cell_small (sourceAt index) (scales.get index).val (scales.get index).property
      budget (clocks.get index) depth (clockLater index)
    let moves := FibreGrid.prepareWithColumns grid parts leftMoves rightMoves small
    have leftRead (label : Fin parameterDegree.value) :
        (moves.column moves.original.word.first).forward label =
          (FibreGrid.ColumnMoves.matching word parts (columnMoves.get index)).forward label :=
      (FibreGrid.prepareWithColumns_first_column grid parts leftMoves rightMoves small label).trans
        (FibreGrid.ColumnMoves.atWord_matching wordRead parts _ _ (columnMoves.get index) label)
    have rightRead (label : Fin parameterDegree.value) :
        (moves.column moves.original.word.last).forward label =
          (FibreGrid.ColumnMoves.matching word parts (columnMoves.get next)).forward label :=
      (FibreGrid.prepareWithColumns_last_column grid parts leftMoves rightMoves small label).trans
        ((FibreGrid.ColumnMoves.atWord_matching wordRead parts _ _ right.val label).trans
          (FibreGrid.ColumnMoves.atParameters_matching word parts _ _ (columns.get next)
            (fun mix => (entry.cyclic index mix.parameter).symm) (columnMoves.get next) label))
    exact (⟨moves, leftRead, rightRead⟩ : SourceMoves entry budget word parts columns columnMoves index grid)
  let moves := DependentVector.ofFn prepareSource
  let rows := DependentVector.ofFn fun index : Fin saved.keys.length =>
    entry.prepareRowPair (sourceAt index) (scales.get index).val (scales.get index).property
      budget (clocks.get index) (clockLater index) (moves.get index).val
  exact ⟨clocks, ⟨depth, fun index => ⟨clockLater index, requiredLater index⟩⟩, word, parts,
    cached, ⟨columns, columnRead⟩, columnMoves, grids, moves, rows⟩

namespace Perimeter

variable {entry : ReciprocalReflection occurrences}
  {budget : Preparation.Budget entry.floor entry.ceiling parameterDegree}
  {scales : DependentVector fun index : Fin saved.keys.length =>
    {value : Fraction.Rational // value = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq ((occurrences.get (sourceAt index)).key.2 - (occurrences.get (sourceAt index)).key.1)}}
  {required : DependentVector fun _ : Fin saved.keys.length => Nat}
  {physical : DependentVector fun index : Fin saved.keys.length =>
    {value : Canonical // value = (occurrences.get (sourceAt index)).point 0}}
  {first : DependentVector fun index : Fin saved.keys.length =>
    PointFibre budget (((occurrences.get (sourceAt index)).point 0)⁻¹)} {initial : Nat}

/-- Read the actual common refinement depth selected from both retained stage vectors. -/
@[expose] def depth (value : Perimeter entry budget scales required physical first initial) : Nat :=
  value.depthData.val

/-- Every original required stage and new radial clock stage is paid by that same retained new depth. -/
theorem depth_lower (value : Perimeter entry budget scales required physical first initial)
    (index : Fin saved.keys.length) : (value.clocks.get index).stage ≤ value.depth ∧
      required.get index ≤ value.depth := value.depthData.property index

/-- Read the actual once-built radial clock word. -/
@[expose] def word (value : Perimeter entry budget scales required physical first initial) : ClockWord value.depth :=
  value.wordData

/-- Read the same ordered radial edge-occurrence vector. -/
@[expose] def parts (value : Perimeter entry budget scales required physical first initial) :
    FibreGrid.ClockEdges value.depth := value.partsData

/-- Read all actual scalar columns and complete materialized fibre vectors. -/
@[expose] def cached (value : Perimeter entry budget scales required physical first initial) :
    DependentVector fun index : Fin saved.keys.length =>
      CachedColumn entry index budget value.word (physical.get index) (first.get index) := value.cachedData

/-- Read only the already-materialized whole columns, without a column producer in the lookup. -/
@[expose] def columns (value : Perimeter entry budget scales required physical first initial) :
    DependentVector fun index : Fin saved.keys.length =>
      Column budget value.depth (fun mix => entry.point (sourceAt index) 0 mix.parameter) := value.columnsData.val

/-- Every column view reads the same retained scalar/fibre cache. -/
theorem columns_eq (value : Perimeter entry budget scales required physical first initial)
    (index : Fin saved.keys.length) : value.columns.get index = (value.cached.get index).column :=
  value.columnsData.property index

/-- Read each complete actual boundary MovePair vector. -/
@[expose] def columnMoves (value : Perimeter entry budget scales required physical first initial) :
    DependentVector fun index : Fin saved.keys.length =>
      FibreGrid.ColumnMoves value.word value.parts _ (value.columns.get index) := value.columnMovesData

/-- Read the actual source grids over those same cyclically shared complete columns. -/
@[expose] def grids (value : Perimeter entry budget scales required physical first initial) :
    DependentVector fun index : Fin saved.keys.length =>
      {grid : SourceGrid entry budget value.columns index // grid.word = value.word} := value.gridsData

/-- Read the remaining grid Moves and their same boundary-action readbacks. -/
@[expose] def moves (value : Perimeter entry budget scales required physical first initial) :
    DependentVector fun index : Fin saved.keys.length =>
      SourceMoves entry budget value.word value.parts value.columns value.columnMoves index
        (value.grids.get index).val := value.movesData

/-- Read both actual endpoint rows in every original source order. -/
@[expose] def rows (value : Perimeter entry budget scales required physical first initial) :
    DependentVector fun index : Fin saved.keys.length =>
      RowPair entry (sourceAt index) (value.moves.get index).val := value.rowsData

/-- Read the retained original source-row action at one native source occurrence. -/
@[expose] def sourceMatching (value : Perimeter entry budget scales required physical first initial)
    (index : Fin saved.keys.length) : Fin.Bijection parameterDegree.value parameterDegree.value :=
  (value.rows.get index).1.val.actual.matching

/-- Read the retained reflected-perimeter-row action at that same original source occurrence. -/
@[expose] def targetMatching (value : Perimeter entry budget scales required physical first initial)
    (index : Fin saved.keys.length) : Fin.Bijection parameterDegree.value parameterDegree.value :=
  (value.rows.get index).2.val.actual.matching

/-- Every actual target row used by the retained perimeter matching has the same normalized reflected source program.

The original native occurrence and actual cached RowPair remain selected
by the same bounded index. The identity concerns the stored row whose
trace supplies targetMatching; it does not replace that matching by a
phase permutation or change the order of its original source occurrences.
-/
theorem target_normalized (value : Perimeter entry budget scales required physical first initial)
    (index : Fin saved.keys.length) (time : Fraction.Rational) :
    (value.rows.get index).2.val.program time * entry.base =
      Gaussian.Basic.conj ((occurrences.get (sourceAt index)).point time * entry.base⁻¹) :=
  (value.rows.get index).target_normalized time

/-- Adjacent original reflected rows have the same retained scalar endpoint.

The original perimeter successor supplies the source occurrences, and
both program readings use their own saved target-row caches.
-/
theorem target_adjacent_program (value : Perimeter entry budget scales required physical first initial)
    (index : Fin saved.keys.length) :
    (value.rows.get index).2.val.program 1 =
      (value.rows.get (Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index)).2.val.program 0 := by
  let next := Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index
  have firstRead : (value.rows.get index).2.val.program 1 = entry.point (sourceAt index) 1 1 :=
    ((value.rows.get index).2.val.program_eq 1).trans (entry.target (sourceAt index) 1).symm
  have nextRead : (value.rows.get next).2.val.program 0 = entry.point (sourceAt next) 0 1 :=
    ((value.rows.get next).2.val.program_eq 0).trans (entry.target (sourceAt next) 0).symm
  exact firstRead.trans ((entry.cyclic index 1).trans nextRead.symm)

/-- Read one original column action using its actual retained MovePairs. -/
def boundaryMatching (value : Perimeter entry budget scales required physical first initial)
    (index : Fin saved.keys.length) : Fin.Bijection parameterDegree.value parameterDegree.value :=
  FibreGrid.ColumnMoves.matching value.word value.parts (value.columnMoves.get index)

/-- The retained row actions commute with the original column and its actual native successor. -/
theorem cell_matching (value : Perimeter entry budget scales required physical first initial)
    (index : Fin saved.keys.length) (sheet : Fin parameterDegree.value) :
    (value.boundaryMatching (Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index)).forward
      ((value.sourceMatching index).forward sheet) =
        (value.targetMatching index).forward ((value.boundaryMatching index).forward sheet) := by
  let moves := (value.moves.get index).val
  let rows := value.rows.get index
  have bottom := rows.1.val.matching sheet
  have through := moves.rows_commute sheet
  have right := (value.moves.get index).property.2 ((moves.row moves.original.word.first).forward sheet)
  have left := (value.moves.get index).property.1 sheet
  have top := rows.2.val.matching ((value.boundaryMatching index).forward sheet)
  exact (congrArg (value.boundaryMatching (Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index)).forward
    bottom).trans (right.symm.trans (through.trans
      ((congrArg (moves.row moves.original.word.last).forward left).trans top.symm)))

/-- The actual base column keeps every original label at its complete original first fibre. -/
theorem base_stationary (value : Perimeter entry budget scales required physical first initial)
    (label : Fin parameterDegree.value) :
    (value.boundaryMatching ⟨0, saved.keys_positive⟩).forward label = label := by
  let zero : Fin saved.keys.length := ⟨0, saved.keys_positive⟩
  have sourceRead : sourceAt zero = occurrences.firstSource := Fin.ext rfl
  have same (mix : Subdivision.Endpoint) :
      entry.point (sourceAt zero) 0 mix.parameter = ((occurrences.get (sourceAt zero)).point 0)⁻¹ :=
    (congrArg (fun source => entry.point source 0 mix.parameter) sourceRead).trans
      ((entry.base_fixed mix.parameter).trans
        (congrArg (fun point : Canonical => point⁻¹)
          (entry.base_eq.trans (congrArg (fun source => (occurrences.get source).point 0) sourceRead.symm))))
  have whole (mix : Fin value.word.val.length) :
      HEq (value.columns.get zero value.word mix) (first.get zero) :=
    (heq_of_eq (congrArg (fun column => column value.word mix) (value.columns_eq zero))).trans
      ((value.cached.get zero).base_data rfl mix)
  exact FibreGrid.ColumnMoves.stationary value.word value.parts _ (value.columns.get zero)
    (value.columnMoves.get zero) _ (first.get zero) same whole label

/-- The complete original-source and reflected-perimeter actions agree after the shared columns cancel.

Both rows retain their actual endpoint owners. The same native successor
column occurs on adjacent grids and at the cyclic return, so only those
actual column actions cancel. The global base column is stationary by
its complete retained-fibre identity, including at genuine degree one.
-/
theorem matching (value : Perimeter entry budget scales required physical first initial)
    (label : Fin parameterDegree.value) :
    (Fin.Bijection.along id (List.ofFn value.sourceMatching)).forward label =
      (Fin.Bijection.along id (List.ofFn value.targetMatching)).forward label := by
  exact Purelib.Geometry.Rectangle.Partition.Transport.indexed_cyclic_rows_eq saved.keys_positive
    value.sourceMatching value.targetMatching value.boundaryMatching value.cell_matching value.base_stationary label

/-- Through a retained native occurrence, the reflected prefix retains its actual terminal column action. -/
theorem prefix_matching (value : Perimeter entry budget scales required physical first initial)
    (through : Fin saved.keys.length) (label : Fin parameterDegree.value) :
    let prefixIndex := fun index : Fin (through.val + 1) => Fin.castLE (Nat.succ_le_of_lt through.isLt) index
    (value.boundaryMatching (Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive through)).forward
        ((Fin.Bijection.along id (List.ofFn fun index => value.sourceMatching (prefixIndex index))).forward label) =
      (Fin.Bijection.along id (List.ofFn fun index => value.targetMatching (prefixIndex index))).forward label := by
  have commute := Purelib.Geometry.Rectangle.Partition.Transport.indexed_cyclic_prefix_commute
    saved.keys_positive (through.val + 1) (Nat.succ_le_of_lt through.isLt)
    value.sourceMatching value.targetMatching value.boundaryMatching value.cell_matching label
  exact commute.trans (congrArg
    (Fin.Bijection.along id (List.ofFn fun index : Fin (through.val + 1) =>
      value.targetMatching (Fin.castLE (Nat.succ_le_of_lt through.isLt) index))).forward
    (value.base_stationary label))

end Perimeter

/-- Complete PointFibre identity preserves its same packed original numerical data. -/
theorem pointData_of_heq {gridLower gridUpper : Fraction.Rational}
    {gridBudget : Preparation.Budget gridLower gridUpper parameterDegree} {a b : Canonical}
    (pointRead : a = b) (first : PointFibre gridBudget a) (last : PointFibre gridBudget b)
    (same : HEq first last) : first.data = last.data := by
  cases pointRead
  exact congrArg PointFibre.data (eq_of_heq same)

namespace CachedColumn

/-- The first clock of the actual cached column retains the supplied whole original initial fibre. -/
theorem first_data {entry : ReciprocalReflection occurrences} {index : Fin saved.keys.length}
    {budget : Preparation.Budget entry.floor entry.ceiling parameterDegree} {depth : Nat}
    {word : ClockWord depth}
    {physical : {value : Canonical // value = (occurrences.get (sourceAt index)).point 0}}
    {first : PointFibre budget (((occurrences.get (sourceAt index)).point 0)⁻¹)}
    (cache : CachedColumn entry index budget word physical first)
    (other : ClockWord depth) : HEq (cache.column other other.first) first :=
  (entry.fibreColumn_first_data (sourceAt index) ⟨0, by constructor <;> decide⟩
    cache.1 word cache.2.val other).trans cache.2.property.1

end CachedColumn

namespace Perimeter

variable {entry : ReciprocalReflection occurrences}
  {budget : Preparation.Budget entry.floor entry.ceiling parameterDegree}
  {scales : DependentVector fun index : Fin saved.keys.length =>
    {value : Fraction.Rational // value = inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
      normSq ((occurrences.get (sourceAt index)).key.2 - (occurrences.get (sourceAt index)).key.1)}}
  {required : DependentVector fun _ : Fin saved.keys.length => Nat}
  {physical : DependentVector fun index : Fin saved.keys.length =>
    {value : Canonical // value = (occurrences.get (sourceAt index)).point 0}}
  {first : DependentVector fun index : Fin saved.keys.length =>
    PointFibre budget (((occurrences.get (sourceAt index)).point 0)⁻¹)} {initial : Nat}

/-- The actual bottom row starts at the complete original seed retained by its native source column. -/
theorem source_data (value : Perimeter entry budget scales required physical first initial)
    (index : Fin saved.keys.length) :
      let row := (value.rows.get index).1.val
      (⟨row.program 0, row.parameter_lower 0 (by constructor <;> decide), row.nodes.get 0⟩ :
      (parameter : Canonical) × PSigma fun paid : entry.floor ≤ normSq parameter =>
        FibreAt budget parameter paid) = (first.get index).data := by
  let moves := (value.moves.get index).val
  have whole : HEq
      (value.columns.get index moves.original.word moves.original.word.first) (first.get index) :=
    (heq_of_eq (congrArg (fun column => column moves.original.word moves.original.word.first)
      (value.columns_eq index))).trans ((value.cached.get index).first_data moves.original.word)
  have pointRead :=
    (congrArg (fun mix : Subdivision.Endpoint => entry.point (sourceAt index) 0 mix.parameter)
      moves.original.word.get_first).trans (entry.source (sourceAt index) 0)
  exact (value.rows.get index).1.property.1.trans (pointData_of_heq pointRead _ _ whole)

/-- The actual bottom row ends at the complete original seed of the cyclic successor column. -/
theorem terminal_data (value : Perimeter entry budget scales required physical first initial)
    (index : Fin saved.keys.length) :
      let row := (value.rows.get index).1.val
      (⟨row.program row.actual.endpoint.parameter,
      row.parameter_lower row.actual.endpoint.parameter row.actual.endpoint.inside, row.actual.lastFibre⟩ :
      (parameter : Canonical) × PSigma fun paid : entry.floor ≤ normSq parameter =>
        FibreAt budget parameter paid) =
      (first.get (Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index)).data := by
  let next := Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index
  let moves := (value.moves.get index).val
  have retagged := Column.atParameters_data (value.columns.get next)
    (fun mix => entry.point (sourceAt index) 1 mix.parameter)
    (fun mix => (entry.cyclic index mix.parameter).symm) moves.original.word moves.original.word.first
  have whole : HEq
      (entry.targetColumn index (value.columns.get next) moves.original.word moves.original.word.first)
      (first.get next) := by
    have original : HEq (value.columns.get next moves.original.word moves.original.word.first) (first.get next) :=
      (heq_of_eq (congrArg (fun column => column moves.original.word moves.original.word.first)
        (value.columns_eq next))).trans ((value.cached.get next).first_data moves.original.word)
    exact retagged.trans original
  have pointRead := (entry.cyclic index (moves.original.word.get moves.original.word.first).parameter).trans
    ((congrArg (fun mix : Subdivision.Endpoint => entry.point (sourceAt next) 0 mix.parameter)
      moves.original.word.get_first).trans (entry.source (sourceAt next) 0))
  exact (value.rows.get index).1.property.2.trans (pointData_of_heq pointRead _ _ whole)

end Perimeter

end ReciprocalReflection

end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences

end PuncturedFaces.CellMeshes.Refinement.Exteriors

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
