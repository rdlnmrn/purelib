module

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters.Homotopy
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
import Purelib.Data.Vector.Dependent
import Purelib.RootIsolation.Power.Frame
import Purelib.RootIsolation.Power.Frame.Linear
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Linear
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Basic

/-! A shared positional fibre bank on the original paid reciprocal homotopy. -/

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

open Preparation.Budget (FibreAt)

variable {gridLower gridUpper : Fraction.Rational}
  {gridBudget : Preparation.Budget gridLower gridUpper parameterDegree}

/-- A retained point and its same-budget complete original fibre at the displayed external parameter.

The supplied budget and stored point retain their original scalar bound
and complete prepared fibre. The external point equality changes neither
the numerical point nor its root frame, preparations or selected labels.
-/
@[expose] def PointFibre (budget : Preparation.Budget gridLower gridUpper parameterDegree)
    (parameter : Canonical) : Type 1 :=
  (point : {value : Canonical // value = parameter}) ×
    PSigma fun lower : gridLower ≤ normSq point.val => FibreAt budget point.val lower

namespace PointFibre

variable {parameter : Canonical}

/-- Read the actual point value retained with the original prepared fibre. -/
@[expose] def point (entry : PointFibre gridBudget parameter) : Canonical := entry.1.val

/-- The retained point has the same original external parameter value. -/
theorem point_eq (entry : PointFibre gridBudget parameter) : entry.point = parameter := entry.1.property

/-- The retained lower bound concerns that same stored point value. -/
theorem lower_bound (entry : PointFibre gridBudget parameter) : gridLower ≤ normSq entry.point := entry.2.1

/-- Read the same original prepared fibre indexed by its retained point value. -/
@[expose] def fibre (entry : PointFibre gridBudget parameter) :
    FibreAt gridBudget entry.point entry.lower_bound := entry.2.2

/-- Store the supplied point, complete fibre, lower bound and external readback without preparation. -/
@[expose] def ofFibre (budget : Preparation.Budget gridLower gridUpper parameterDegree)
    (parameter : Canonical) (paid : gridLower ≤ normSq parameter)
    (owned : FibreAt budget parameter paid) : PointFibre budget parameter :=
  ⟨⟨parameter, rfl⟩, paid, owned⟩

/-- Prepare one original positive frame and its fibre using the same actual point and scalar budget.

The original numerical constructors occur once in their original order.
Existing prepared fibres use ofFibre instead, without this preparation.
-/
def prepare (budget : Preparation.Budget gridLower gridUpper parameterDegree) (parameter : Canonical)
    (lower : gridLower ≤ normSq parameter) (upper : normSq parameter ≤ budget.upper) :
    PointFibre budget parameter := by
  have positive : 0 < normSq parameter :=
    ((congrArg (fun bound : Fraction.Rational => 0 < bound) budget.lower_eq).mp
      budget.lower_positive).trans_le lower
  have nonzero : parameter ≠ 0 := by
    intro zero
    have scalar := (congrArg normSq zero).trans Gaussian.Norm.Basic.normSq_zero
    exact (positive.trans_eq scalar).2 (Fraction.Order.Basic.le_refl 0)
  let original := Power.Frame.Realization.ofPositiveParameter nonzero parameterDegree
  let fibre := FibreAt.ofPositiveOriginal budget parameter lower upper original
  exact PointFibre.ofFibre budget parameter lower fibre

end PointFibre

/-- Scalar point transport retains the complete original fibre and all its selected labels. -/
private def castPointFibre (budget : Preparation.Budget gridLower gridUpper parameterDegree)
    {first last : Canonical} (same : first = last) (fibre : PointFibre budget first) : PointFibre budget last :=
  same ▸ fibre

/-- Scalar point transport does not replace any retained fibre data. -/
private theorem castPointFibre_heq (budget : Preparation.Budget gridLower gridUpper parameterDegree)
    {first last : Canonical} (same : first = last) (fibre : PointFibre budget first) :
    HEq (castPointFibre budget same fibre) fibre := by
  cases same
  rfl

/-- Actual point equality turns complete retained-fibre agreement into typed scalar transport. -/
private theorem pointFibre_transport_eq (budget : Preparation.Budget gridLower gridUpper parameterDegree)
    {firstPoint lastPoint : Canonical} (same : firstPoint = lastPoint)
    (first : PointFibre budget firstPoint) (last : PointFibre budget lastPoint) (data : HEq first last) :
    Eq.mp (congrArg (fun parameter : Canonical => PointFibre budget parameter) same) first = last := by
  cases same
  exact eq_of_heq data

/-- The same original finite dyadic unit clock, including both actual endpoints. -/
@[expose] def ClockWord (depth : Nat) : Type :=
  Subdivision.EndpointWord depth ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩

/-- The original first and final positions in a unit clock word are different. -/
private theorem clock_positions {depth : Nat} (word : ClockWord depth) : word.first ≠ word.last :=
  word.first_ne_last (by
    intro same
    have scalar := congrArg Subdivision.Endpoint.parameter same
    exact (show ¬ ((0 : Fraction.Rational) = 1) by decide) scalar)

/-- A complete endpoint column read at the bounded positions of its same original dyadic clock.

The word argument changes only its proof-bearing presentation. A retained
column supplies these reads by transporting indices into its actual saved
word, without preparing another point or fibre.
-/
@[expose] def Column (budget : Preparation.Budget gridLower gridUpper parameterDegree)
    (depth : Nat) (parameterAt : Subdivision.Endpoint → Canonical) : Type 1 :=
  (word : ClockWord depth) → (mix : Fin word.val.length) → PointFibre budget (parameterAt (word.get mix))

namespace Column

variable {depth : Nat} {parameterAt : Subdivision.Endpoint → Canonical}

/-- Materialize one complete column once, preserving its supplied original initial fibre.

The returned value is the actual bounded fibre vector. No preparation
is placed in a later column-reading function. The initial position uses
the supplied whole fibre; each other position prepares one original fibre.
-/
def prepare (budget : Preparation.Budget gridLower gridUpper parameterDegree)
    (parameterAt : Subdivision.Endpoint → Canonical) (word : ClockWord depth)
    (first : PointFibre budget (parameterAt ⟨0, by constructor <;> decide⟩))
    (bounds : ∀ mix, gridLower ≤ normSq (parameterAt mix) ∧ normSq (parameterAt mix) ≤ budget.upper) :
    {values : DependentVector fun mix : Fin word.val.length => PointFibre budget (parameterAt (word.get mix)) //
      HEq (values.get word.first) first} := by
  let count := word.val.length
  let start : Fin count := ⟨0, word.first.isLt⟩
  have start_eq : start = word.first := rfl
  let entry := fun mix : Fin count =>
    if atFirst : mix = start then
      castPointFibre budget
        (congrArg parameterAt ((congrArg word.get (atFirst.trans start_eq)).trans word.get_first)).symm first
    else
      let parameter := parameterAt (word.get mix)
      let paid := bounds (word.get mix)
      PointFibre.prepare budget parameter paid.1 paid.2
  let values := DependentVector.ofFn entry
  refine ⟨values, ?_⟩
  have read := DependentVector.ofFn_get entry word.first
  have same : HEq (entry word.first) first := by
    unfold entry
    rewrite [dite_eq_left start_eq.symm]
    exact castPointFibre_heq budget _ first
  exact (heq_of_eq read).trans same

/-- Materialize one column while retaining both supplied original endpoint fibres.

The two bounded positions are distinct even when their parameter values
coincide. The first and last branches reuse their complete supplied
fibres; only interior positions prepare a new original fibre.
-/
def prepareWithEnds (budget : Preparation.Budget gridLower gridUpper parameterDegree)
    (parameterAt : Subdivision.Endpoint → Canonical) (word : ClockWord depth)
    (first : PointFibre budget (parameterAt ⟨0, by constructor <;> decide⟩))
    (last : PointFibre budget (parameterAt ⟨1, by constructor <;> decide⟩))
    (bounds : ∀ mix, gridLower ≤ normSq (parameterAt mix) ∧ normSq (parameterAt mix) ≤ budget.upper) :
    {values : DependentVector fun mix : Fin word.val.length => PointFibre budget (parameterAt (word.get mix)) //
      HEq (values.get word.first) first ∧ HEq (values.get word.last) last} := by
  let count := word.val.length
  let start : Fin count := ⟨0, word.first.isLt⟩
  let finish : Fin count := ⟨count - 1, word.last.isLt⟩
  have start_eq : start = word.first := rfl
  have finish_eq : finish = word.last := rfl
  let entry := fun mix : Fin count =>
    if atFirst : mix = start then
      castPointFibre budget
        (congrArg parameterAt ((congrArg word.get (atFirst.trans start_eq)).trans word.get_first)).symm first
    else if atLast : mix = finish then
      castPointFibre budget
        (congrArg parameterAt ((congrArg word.get (atLast.trans finish_eq)).trans word.get_last)).symm last
    else
      let parameter := parameterAt (word.get mix)
      let paid := bounds (word.get mix)
      PointFibre.prepare budget parameter paid.1 paid.2
  let values := DependentVector.ofFn entry
  refine ⟨values, ?_, ?_⟩
  · have read := DependentVector.ofFn_get entry word.first
    have same : HEq (entry word.first) first := by
      unfold entry
      rewrite [dite_eq_left start_eq.symm]
      exact castPointFibre_heq budget _ first
    exact (heq_of_eq read).trans same
  · have read := DependentVector.ofFn_get entry word.last
    have same : HEq (entry word.last) last := by
      have notFirst : word.last ≠ start := fun same => clock_positions word (same.trans start_eq).symm
      unfold entry
      rewrite [dite_eq_right notFirst, dite_eq_left finish_eq.symm]
      exact castPointFibre_heq budget _ last
    exact (heq_of_eq read).trans same

/-- Read the same stored complete column through an equal presentation of its original clock word. -/
def ofValues (word : ClockWord depth)
    (values : DependentVector fun mix : Fin word.val.length => PointFibre gridBudget (parameterAt (word.get mix))) :
    Column gridBudget depth parameterAt := fun other mix =>
  have wordRead : word.val = other.val := word.property.trans other.property.symm
  let position := Fin.cast (congrArg List.length wordRead).symm mix
  have pointRead : word.get position = other.get mix := getElem_congr wordRead rfl position.isLt
  castPointFibre gridBudget (congrArg parameterAt pointRead) (values.get position)

/-- Reading the column at its retained original word preserves the complete supplied entry. -/
theorem ofValues_data (word : ClockWord depth)
    (values : DependentVector fun mix : Fin word.val.length => PointFibre gridBudget (parameterAt (word.get mix)))
    (mix : Fin word.val.length) : HEq (ofValues word values word mix) (values.get mix) := by
  let wordRead : word.val = word.val := word.property.trans word.property.symm
  let position := Fin.cast (congrArg List.length wordRead).symm mix
  have pointRead : word.get position = word.get mix := getElem_congr wordRead rfl position.isLt
  have atPosition : position = mix := Fin.ext rfl
  have selected : HEq (values.get position) (values.get mix) := by
    cases atPosition
    rfl
  exact (castPointFibre_heq gridBudget (congrArg parameterAt pointRead) (values.get position)).trans selected

/-- The first position of every equal-depth clock presentation reads the same whole original first fibre. -/
theorem ofValues_first_data (word : ClockWord depth)
    (values : DependentVector fun mix : Fin word.val.length => PointFibre gridBudget (parameterAt (word.get mix)))
    (other : ClockWord depth) : HEq (ofValues word values other other.first) (values.get word.first) := by
  let wordRead : word.val = other.val := word.property.trans other.property.symm
  let position := Fin.cast (congrArg List.length wordRead).symm other.first
  have atFirst : position = word.first := Fin.ext rfl
  have pointRead : word.get position = other.get other.first := getElem_congr wordRead rfl position.isLt
  have selected : HEq (values.get position) (values.get word.first) := by
    cases atFirst
    rfl
  exact (castPointFibre_heq gridBudget (congrArg parameterAt pointRead) (values.get position)).trans selected

/-- A fixed endpoint column reads the same supplied fibre at every retained clock position. -/
def constant (parameterAt : Subdivision.Endpoint → Canonical) {parameter : Canonical}
    (value : PointFibre gridBudget parameter) (same : ∀ mix, parameterAt mix = parameter) :
    Column gridBudget depth parameterAt := fun word mix =>
  castPointFibre gridBudget (same (word.get mix)).symm value

/-- A fixed-column read retains its supplied whole fibre, including all original numerical parents. -/
theorem constant_data (parameterAt : Subdivision.Endpoint → Canonical) {parameter : Canonical}
    (value : PointFibre gridBudget parameter) (same : ∀ mix, parameterAt mix = parameter)
    (word : ClockWord depth) (mix : Fin word.val.length) :
    HEq (constant parameterAt value same word mix) value :=
  castPointFibre_heq gridBudget _ value

/-- Retag the same whole cached column at pointwise equal external parameters. -/
def atParameters (column : Column gridBudget depth parameterAt)
    (other : Subdivision.Endpoint → Canonical) (same : ∀ mix, parameterAt mix = other mix) :
    Column gridBudget depth other := fun word mix =>
  castPointFibre gridBudget (same (word.get mix)) (column word mix)

/-- Pointwise scalar retagging preserves every complete original fibre in the retained column. -/
theorem atParameters_data (column : Column gridBudget depth parameterAt)
    (other : Subdivision.Endpoint → Canonical) (same : ∀ mix, parameterAt mix = other mix)
    (word : ClockWord depth) (mix : Fin word.val.length) :
    HEq (atParameters column other same word mix) (column word mix) :=
  castPointFibre_heq gridBudget _ (column word mix)

/-- Transporting a retagged column entry back recovers the same complete original entry. -/
theorem atParameters_eq (column : Column gridBudget depth parameterAt)
    (other : Subdivision.Endpoint → Canonical) (same : ∀ mix, parameterAt mix = other mix)
    (word : ClockWord depth) (mix : Fin word.val.length) :
    Eq.mp (congrArg (fun point => PointFibre gridBudget point) (same (word.get mix)).symm)
      (atParameters column other same word mix) = column word mix :=
  pointFibre_transport_eq gridBudget (same (word.get mix)).symm
    (atParameters column other same word mix) (column word mix) (atParameters_data column other same word mix)

end Column

/-- The original two-clock word and fibre bank with complete supplied moving endpoint columns.

Rows index mixing clocks and columns index spatial clocks. The actual
boundary column reads remain whole original PointFibre values; equal
radicands at distinct positions never merge their supplied owners.
-/
@[expose] def FibreGrid (budget : Preparation.Budget gridLower gridUpper parameterDegree) (depth : Nat)
    (parameterAt : Subdivision.Endpoint → Subdivision.Endpoint → Canonical)
    (first : Column budget depth (fun mix => parameterAt ⟨0, by constructor <;> decide⟩ mix))
    (last : Column budget depth (fun mix => parameterAt ⟨1, by constructor <;> decide⟩ mix)) : Type 3 :=
  (word : ClockWord depth) ×
    {values : DependentVector fun mix : Fin word.val.length =>
      DependentVector fun time : Fin word.val.length =>
        PointFibre budget (parameterAt (word.get time) (word.get mix)) //
      (∀ mix, HEq ((values.get mix).get word.first) (first word mix)) ∧
      (∀ mix, HEq ((values.get mix).get word.last) (last word mix))}

section GridConstruction

variable {depth : Nat} {parameterAt : Subdivision.Endpoint → Subdivision.Endpoint → Canonical}
  {first : Column gridBudget depth (fun mix => parameterAt ⟨0, by constructor <;> decide⟩ mix)}
  {last : Column gridBudget depth (fun mix => parameterAt ⟨1, by constructor <;> decide⟩ mix)}

/-- Reuse an actual supplied boundary entry or prepare one original interior fibre by its bounded position. -/
private def prepareGridEntry (budget : Preparation.Budget gridLower gridUpper parameterDegree)
    (parameterAt : Subdivision.Endpoint → Subdivision.Endpoint → Canonical) (word : ClockWord depth)
    (start finish : Fin word.val.length) (start_eq : start = word.first) (finish_eq : finish = word.last)
    (first : Column budget depth (fun mix => parameterAt ⟨0, by constructor <;> decide⟩ mix))
    (last : Column budget depth (fun mix => parameterAt ⟨1, by constructor <;> decide⟩ mix))
    (bounds : ∀ time mix, gridLower ≤ normSq (parameterAt time mix) ∧
      normSq (parameterAt time mix) ≤ budget.upper) (mix time : Fin word.val.length) :
    PointFibre budget (parameterAt (word.get time) (word.get mix)) := by
  if atFirst : time = start then
    have zero := (congrArg word.get (atFirst.trans start_eq)).trans word.get_first
    exact castPointFibre budget
      (congrArg (fun clock => parameterAt clock (word.get mix)) zero).symm (first word mix)
  else if atLast : time = finish then
    have one := (congrArg word.get (atLast.trans finish_eq)).trans word.get_last
    exact castPointFibre budget
      (congrArg (fun clock => parameterAt clock (word.get mix)) one).symm (last word mix)
  else
    let parameter := parameterAt (word.get time) (word.get mix)
    have paid := bounds (word.get time) (word.get mix)
    exact PointFibre.prepare budget parameter paid.1 paid.2

/-- The first-column branch returns the complete supplied entry at the same bounded mixing position. -/
private theorem prepareGridEntry_first (budget : Preparation.Budget gridLower gridUpper parameterDegree)
    (parameterAt : Subdivision.Endpoint → Subdivision.Endpoint → Canonical) (word : ClockWord depth)
    (start finish : Fin word.val.length) (start_eq : start = word.first) (finish_eq : finish = word.last)
    (first : Column budget depth (fun mix => parameterAt ⟨0, by constructor <;> decide⟩ mix))
    (last : Column budget depth (fun mix => parameterAt ⟨1, by constructor <;> decide⟩ mix))
    (bounds : ∀ time mix, gridLower ≤ normSq (parameterAt time mix) ∧
      normSq (parameterAt time mix) ≤ budget.upper) (mix : Fin word.val.length) :
    HEq (prepareGridEntry budget parameterAt word start finish start_eq finish_eq first last bounds
      mix word.first) (first word mix) := by
  unfold prepareGridEntry
  rewrite [dite_eq_left start_eq.symm]
  exact castPointFibre_heq budget _ (first word mix)

/-- The final-column branch returns its own complete supplied entry even at equal endpoint radicands. -/
private theorem prepareGridEntry_last (budget : Preparation.Budget gridLower gridUpper parameterDegree)
    (parameterAt : Subdivision.Endpoint → Subdivision.Endpoint → Canonical) (word : ClockWord depth)
    (start finish : Fin word.val.length) (start_eq : start = word.first) (finish_eq : finish = word.last)
    (first : Column budget depth (fun mix => parameterAt ⟨0, by constructor <;> decide⟩ mix))
    (last : Column budget depth (fun mix => parameterAt ⟨1, by constructor <;> decide⟩ mix))
    (bounds : ∀ time mix, gridLower ≤ normSq (parameterAt time mix) ∧
      normSq (parameterAt time mix) ≤ budget.upper) (mix : Fin word.val.length) :
    HEq (prepareGridEntry budget parameterAt word start finish start_eq finish_eq first last bounds
      mix word.last) (last word mix) := by
  have notFirst : word.last ≠ start := fun same => clock_positions word (same.trans start_eq).symm
  unfold prepareGridEntry
  rewrite [dite_eq_right notFirst, dite_eq_left finish_eq.symm]
  exact castPointFibre_heq budget _ (last word mix)

namespace FibreGrid

/-- Materialize the original grid once, retaining both complete supplied boundary columns.

The word and column values are supplied caches. Only an interior bounded
position constructs an original positive frame and its same-budget fibre.
The two boundary tests retain the original positional order.
-/
def prepare (budget : Preparation.Budget gridLower gridUpper parameterDegree)
    (parameterAt : Subdivision.Endpoint → Subdivision.Endpoint → Canonical) (word : ClockWord depth)
    (first : Column budget depth (fun mix => parameterAt ⟨0, by constructor <;> decide⟩ mix))
    (last : Column budget depth (fun mix => parameterAt ⟨1, by constructor <;> decide⟩ mix))
    (bounds : ∀ time mix, gridLower ≤ normSq (parameterAt time mix) ∧
      normSq (parameterAt time mix) ≤ budget.upper) : FibreGrid budget depth parameterAt first last := by
  let count := word.val.length
  let start : Fin count := ⟨0, word.first.isLt⟩
  let finish : Fin count := ⟨count - 1, word.last.isLt⟩
  have start_eq : start = word.first := rfl
  have finish_eq : finish = word.last := rfl
  let entries := fun mix time => prepareGridEntry budget parameterAt word
    start finish start_eq finish_eq first last bounds mix time
  let values := DependentVector.ofFn (size := count) fun mix =>
    DependentVector.ofFn (size := count) (entries mix)
  refine ⟨word, values, ?_, ?_⟩
  · intro mix
    have row := DependentVector.ofFn_get (fun index => DependentVector.ofFn (entries index)) mix
    have column := DependentVector.ofFn_get (entries mix) word.first
    have selected := (congrArg (fun cached => cached.get word.first) row).trans column
    exact (heq_of_eq selected).trans
      (prepareGridEntry_first budget parameterAt word start finish start_eq finish_eq first last bounds mix)
  · intro mix
    have row := DependentVector.ofFn_get (fun index => DependentVector.ofFn (entries index)) mix
    have column := DependentVector.ofFn_get (entries mix) word.last
    have selected := (congrArg (fun cached => cached.get word.last) row).trans column
    exact (heq_of_eq selected).trans
      (prepareGridEntry_last budget parameterAt word start finish start_eq finish_eq first last bounds mix)

/-- Read the actual clock word retained before all fibre callbacks. -/
@[expose] def word (grid : FibreGrid gridBudget depth parameterAt first last) : ClockWord depth := grid.1

/-- The generic producer retains exactly the supplied original clock-word value. -/
theorem prepare_word (budget : Preparation.Budget gridLower gridUpper parameterDegree)
    (parameterAt : Subdivision.Endpoint → Subdivision.Endpoint → Canonical) (word : ClockWord depth)
    (first : Column budget depth (fun mix => parameterAt ⟨0, by constructor <;> decide⟩ mix))
    (last : Column budget depth (fun mix => parameterAt ⟨1, by constructor <;> decide⟩ mix))
    (bounds : ∀ time mix, gridLower ≤ normSq (parameterAt time mix) ∧
      normSq (parameterAt time mix) ≤ budget.upper) :
    (prepare budget parameterAt word first last bounds).word = word := by
  rfl

/-- Read the original cached fibre at its actual bounded row and column without repeating preparation. -/
@[expose] def get (grid : FibreGrid gridBudget depth parameterAt first last)
    (mix time : Fin grid.word.val.length) :
    PointFibre gridBudget (parameterAt (grid.word.get time) (grid.word.get mix)) :=
  (grid.2.val.get mix).get time

/-- The first spatial clock reads the supplied moving left column at that same row. -/
theorem left_point (grid : FibreGrid gridBudget depth parameterAt first last) (mix : Fin grid.word.val.length) :
    parameterAt (grid.word.get grid.word.first) (grid.word.get mix) =
      parameterAt ⟨0, by constructor <;> decide⟩ (grid.word.get mix) :=
  congrArg (fun time => parameterAt time (grid.word.get mix)) grid.word.get_first

/-- The final spatial clock reads the supplied moving right column at that same row. -/
theorem right_point (grid : FibreGrid gridBudget depth parameterAt first last) (mix : Fin grid.word.val.length) :
    parameterAt (grid.word.get grid.word.last) (grid.word.get mix) =
      parameterAt ⟨1, by constructor <;> decide⟩ (grid.word.get mix) :=
  congrArg (fun time => parameterAt time (grid.word.get mix)) grid.word.get_last

/-- Scalar left-boundary transport recovers the same complete supplied column entry. -/
theorem left_eq (grid : FibreGrid gridBudget depth parameterAt first last) (mix : Fin grid.word.val.length) :
    Eq.mp (congrArg (fun point => PointFibre gridBudget point) (grid.left_point mix))
      (grid.get mix grid.word.first) = first grid.word mix :=
  pointFibre_transport_eq gridBudget (grid.left_point mix) _ _ (grid.2.property.1 mix)

/-- Scalar right-boundary transport recovers the same complete supplied column entry. -/
theorem right_eq (grid : FibreGrid gridBudget depth parameterAt first last) (mix : Fin grid.word.val.length) :
    Eq.mp (congrArg (fun point => PointFibre gridBudget point) (grid.right_point mix))
      (grid.get mix grid.word.last) = last grid.word mix :=
  pointFibre_transport_eq gridBudget (grid.right_point mix) _ _ (grid.2.property.2 mix)

end FibreGrid

end GridConstruction

/-- The original fixed-endpoint reciprocal chord is the same grid family with constant supplied columns. -/
abbrev FibreGrid.Fixed (payment : HomotopyPayment sampling parameterDegree) (edge : Subdivision.ParameterEdge)
    (first : PointFibre payment.budget ((occurrences.get source).point edge.left.parameter)⁻¹)
    (last : PointFibre payment.budget ((occurrences.get source).point edge.right.parameter)⁻¹) : Type 3 :=
  FibreGrid payment.budget payment.clocks.stage
    (fun time mix => (occurrences.get source).reciprocalChord edge time.parameter mix.parameter)
    (Column.constant _ first (fun mix => (occurrences.get source).reciprocalChord_left edge mix.parameter))
    (Column.constant _ last (fun mix => (occurrences.get source).reciprocalChord_right edge mix.parameter))

/-- Prepare the original reciprocal-chord grid with its unchanged actual word, bounds and endpoint fibres.

The original Sampling and Payment derive the band internally. The same
dyadic word is prepared once before the original positional grid loop;
the two supplied constant columns retain their entire original fibres.
-/
def prepareFibreGrid (payment : HomotopyPayment sampling parameterDegree)
    (lower_eq : lower = bank.radius ^ 2) (upper_eq : upper = bank.ambient.normSqBound)
    (edge : Subdivision.ParameterEdge)
    (member : edge ∈ Subdivision.dyadicEdges payment.clocks.stage
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩)
    (first : PointFibre payment.budget ((occurrences.get source).point edge.left.parameter)⁻¹)
    (last : PointFibre payment.budget ((occurrences.get source).point edge.right.parameter)⁻¹) :
    FibreGrid.Fixed payment edge first last := by
  let occurrence := occurrences.get source
  let word := Subdivision.EndpointWord.build payment.clocks.stage
    ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩
  have bounds (time mix : Subdivision.Endpoint) :
      sampling.floor.val / 4 ≤ normSq (occurrence.reciprocalChord edge time.parameter mix.parameter) ∧
      normSq (occurrence.reciprocalChord edge time.parameter mix.parameter) ≤ payment.budget.upper := by
    have paid := reciprocal_chord_homotopy_bounds occurrences source lower upper lower_eq upper_eq sampling
      payment.clocks.stage payment.clocks.lower edge member time.parameter mix.parameter time.inside mix.inside
    exact ⟨paid.1, paid.2.trans_eq payment.budget.upper_eq.symm⟩
  exact FibreGrid.prepare payment.budget
    (fun time mix => occurrence.reciprocalChord edge time.parameter mix.parameter) word
    (Column.constant _ first (fun mix => occurrence.reciprocalChord_left edge mix.parameter))
    (Column.constant _ last (fun mix => occurrence.reciprocalChord_right edge mix.parameter)) bounds

namespace FibreGrid

variable {payment : HomotopyPayment sampling parameterDegree} {edge : Subdivision.ParameterEdge}
  {first : PointFibre payment.budget ((occurrences.get source).point edge.left.parameter)⁻¹}
  {last : PointFibre payment.budget ((occurrences.get source).point edge.right.parameter)⁻¹}

/-- The fixed client's first spatial clock is its original reciprocal source endpoint. -/
theorem first_point (grid : Fixed payment edge first last) (mix : Fin grid.word.val.length) :
    (occurrences.get source).reciprocalChord edge (grid.word.get grid.word.first).parameter
      (grid.word.get mix).parameter = ((occurrences.get source).point edge.left.parameter)⁻¹ :=
  (grid.left_point mix).trans ((occurrences.get source).reciprocalChord_left edge (grid.word.get mix).parameter)

/-- The fixed client's final spatial clock is its original reciprocal target endpoint. -/
theorem last_point (grid : Fixed payment edge first last) (mix : Fin grid.word.val.length) :
    (occurrences.get source).reciprocalChord edge (grid.word.get grid.word.last).parameter
      (grid.word.get mix).parameter = ((occurrences.get source).point edge.right.parameter)⁻¹ :=
  (grid.right_point mix).trans ((occurrences.get source).reciprocalChord_right edge (grid.word.get mix).parameter)

/-- The fixed client's left transport recovers its same complete original source fibre. -/
theorem first_eq (grid : Fixed payment edge first last) (mix : Fin grid.word.val.length) :
    Eq.mp (congrArg (fun parameter : Canonical => PointFibre payment.budget parameter)
      (grid.first_point (payment := payment) mix))
      (grid.get mix grid.word.first) = first :=
  pointFibre_transport_eq payment.budget (grid.first_point (payment := payment) mix) _ first
    ((grid.2.property.1 mix).trans (Column.constant_data _ first _ grid.word mix))

/-- The fixed client's right transport recovers its same complete original target fibre. -/
theorem last_eq (grid : Fixed payment edge first last) (mix : Fin grid.word.val.length) :
    Eq.mp (congrArg (fun parameter : Canonical => PointFibre payment.budget parameter)
      (grid.last_point (payment := payment) mix))
      (grid.get mix grid.word.last) = last :=
  pointFibre_transport_eq payment.budget (grid.last_point (payment := payment) mix) _ last
    ((grid.2.property.2 mix).trans (Column.constant_data _ last _ grid.word mix))

end FibreGrid

end ReciprocalChordSampling.HomotopyPayment

namespace ReciprocalReflection

open ReciprocalChordSampling.HomotopyPayment
open ClearSheetContinuation (Subdivision)

variable {occurrences : saved.SourceOccurrences}

/-- Prepare one actual scalar reflection column once, preserving its supplied original initial fibre.

The scalar column already stores its original inverse, reflected endpoint
and direction. Its point values are read directly during this bounded
materialization. The returned fibre vector is retained before any grid
or column-query callback, and the original initial fibre is not prepared again.
-/
def prepareFibreColumn (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    (time : Subdivision.Endpoint) {sourcePoint inverse : Canonical}
    (column : {actual : Affine.ReciprocalRadial.Reflection sourcePoint entry.reciprocal //
      sourcePoint = (occurrences.get source).point time.parameter ∧ actual.1.val = inverse})
    {parameterDegree : Nat.Positive.RootDegree}
    (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree) {depth : Nat}
    (word : ClockWord depth) (first : PointFibre budget inverse) :
    {values : DependentVector fun mix : Fin word.val.length =>
      PointFibre budget (column.val.point (word.get mix).parameter) // HEq (values.get word.first) first} := by
  have zeroRead : column.val.point 0 = inverse := column.val.endpoints.1.trans
    (column.val.1.property.symm.trans column.property.2)
  let initial := castPointFibre budget zeroRead.symm first
  have bounds (mix : Subdivision.Endpoint) :
      entry.floor ≤ normSq (column.val.point mix.parameter) ∧
      normSq (column.val.point mix.parameter) ≤ budget.upper := by
    have original := entry.column_bounds source time column mix.inside
    exact ⟨original.1, original.2.trans_eq budget.upper_eq.symm⟩
  let values := Column.prepare budget (fun mix => column.val.point mix.parameter) word initial bounds
  exact ⟨values.val, values.property.trans (castPointFibre_heq budget _ first)⟩

/-- Read the same actual retained column vector under its original occurrence parameter indices. -/
def fibreColumn (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    (time : Subdivision.Endpoint) {sourcePoint inverse : Canonical}
    (column : {actual : Affine.ReciprocalRadial.Reflection sourcePoint entry.reciprocal //
      sourcePoint = (occurrences.get source).point time.parameter ∧ actual.1.val = inverse})
    {parameterDegree : Nat.Positive.RootDegree}
    {budget : Preparation.Budget entry.floor entry.ceiling parameterDegree} {depth : Nat}
    (word : ClockWord depth)
    (values : DependentVector fun mix : Fin word.val.length =>
      PointFibre budget (column.val.point (word.get mix).parameter)) :
    Column budget depth (fun mix => entry.point source time.parameter mix.parameter) :=
  Column.atParameters
    (Column.ofValues (parameterAt := fun mix : Subdivision.Endpoint => column.val.point mix.parameter) word values)
    _ (fun mix => entry.column_point source time column mix.parameter)

/-- The actual column view reads the identical supplied stored fibre at the same original clock word. -/
theorem fibreColumn_data (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    (time : Subdivision.Endpoint) {sourcePoint inverse : Canonical}
    (column : {actual : Affine.ReciprocalRadial.Reflection sourcePoint entry.reciprocal //
      sourcePoint = (occurrences.get source).point time.parameter ∧ actual.1.val = inverse})
    {parameterDegree : Nat.Positive.RootDegree}
    {budget : Preparation.Budget entry.floor entry.ceiling parameterDegree} {depth : Nat}
    (word : ClockWord depth)
    (values : DependentVector fun mix : Fin word.val.length =>
      PointFibre budget (column.val.point (word.get mix).parameter)) (mix : Fin word.val.length) :
    HEq (entry.fibreColumn source time column word values word mix) (values.get mix) :=
  (Column.atParameters_data
    (Column.ofValues (parameterAt := fun mix : Subdivision.Endpoint => column.val.point mix.parameter) word values) _
    (fun clock => entry.column_point source time column clock.parameter) word mix).trans
      (Column.ofValues_data (parameterAt := fun clock : Subdivision.Endpoint =>
        column.val.point clock.parameter) word values mix)

/-- Every clock presentation of the retained radial column starts in the same whole supplied first vector entry. -/
theorem fibreColumn_first_data (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    (time : Subdivision.Endpoint) {sourcePoint inverse : Canonical}
    (column : {actual : Affine.ReciprocalRadial.Reflection sourcePoint entry.reciprocal //
      sourcePoint = (occurrences.get source).point time.parameter ∧ actual.1.val = inverse})
    {parameterDegree : Nat.Positive.RootDegree}
    {budget : Preparation.Budget entry.floor entry.ceiling parameterDegree} {depth : Nat}
    (word : ClockWord depth)
    (values : DependentVector fun mix : Fin word.val.length =>
      PointFibre budget (column.val.point (word.get mix).parameter)) (other : ClockWord depth) :
    HEq (entry.fibreColumn source time column word values other other.first) (values.get word.first) :=
  (Column.atParameters_data
    (Column.ofValues (parameterAt := fun mix : Subdivision.Endpoint => column.val.point mix.parameter) word values) _
    (fun clock => entry.column_point source time column clock.parameter) other other.first).trans
      (Column.ofValues_first_data (parameterAt := fun clock : Subdivision.Endpoint =>
        column.val.point clock.parameter) word values other)

/-- Materialize the radial comparison on the same supplied whole moving endpoint columns.

The positive band follows from the actual original source bounds and
retained global reflection cache. The supplied clock word and both
complete columns remain values; only interior grid positions prepare
an original frame and its same-budget fibre.
-/
def prepareGrid (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    {parameterDegree : Nat.Positive.RootDegree}
    (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree) {depth : Nat}
    (word : ClockWord depth)
    (first : Column budget depth (fun mix => entry.point source 0 mix.parameter))
    (last : Column budget depth (fun mix => entry.point source 1 mix.parameter)) :
    FibreGrid budget depth (fun time mix => entry.point source time.parameter mix.parameter) first last := by
  have bounds (time mix : Subdivision.Endpoint) :
      entry.floor ≤ normSq (entry.point source time.parameter mix.parameter) ∧
      normSq (entry.point source time.parameter mix.parameter) ≤ budget.upper := by
    have original := entry.bounds source time.inside mix.inside
    exact ⟨original.1, original.2.trans_eq budget.upper_eq.symm⟩
  exact FibreGrid.prepare budget (fun time mix => entry.point source time.parameter mix.parameter)
    word first last bounds

/-- The radial grid retains the identical supplied original clock word. -/
theorem prepareGrid_word (entry : ReciprocalReflection occurrences) (source : Fin saved.positions.length)
    {parameterDegree : Nat.Positive.RootDegree}
    (budget : Preparation.Budget entry.floor entry.ceiling parameterDegree) {depth : Nat}
    (word : ClockWord depth)
    (first : Column budget depth (fun mix => entry.point source 0 mix.parameter))
    (last : Column budget depth (fun mix => entry.point source 1 mix.parameter)) :
    (entry.prepareGrid source budget word first last).word = word := by
  rfl

/-- Retag a shared complete final column as its actual cyclic successor's initial column.

The original signed perimeter endpoint law supplies the scalar equality
at every clock. The original column is transported as a whole; no new
frame, fibre, root selection or coordinate lookup is performed.
-/
@[expose] def cyclicColumn (entry : ReciprocalReflection occurrences) (index : Fin saved.keys.length)
    {parameterDegree : Nat.Positive.RootDegree}
    {budget : Preparation.Budget entry.floor entry.ceiling parameterDegree} {depth : Nat}
    (column : Column budget depth (fun mix =>
      entry.point (Fin.cast saved.positions_length.symm index) 1 mix.parameter)) :
    Column budget depth (fun mix => entry.point (Fin.cast saved.positions_length.symm
      (Fin.Cyclic.Successor.cyclicSuccessor saved.keys_positive index)) 0 mix.parameter) :=
  Column.atParameters column _ (fun mix => entry.cyclic index mix.parameter)

/-- The actual global base column retains its same complete supplied fibre at every clock. -/
def baseColumn (entry : ReciprocalReflection occurrences)
    {parameterDegree : Nat.Positive.RootDegree}
    {budget : Preparation.Budget entry.floor entry.ceiling parameterDegree} {depth : Nat}
    (value : PointFibre budget entry.base⁻¹) :
    Column budget depth (fun mix => entry.point occurrences.firstSource 0 mix.parameter) :=
  Column.constant _ value (fun mix => entry.base_fixed mix.parameter)

/-- The true final source retains that same original base-column fibre at its closing boundary. -/
def closingColumn (entry : ReciprocalReflection occurrences)
    {parameterDegree : Nat.Positive.RootDegree}
    {budget : Preparation.Budget entry.floor entry.ceiling parameterDegree} {depth : Nat}
    (value : PointFibre budget entry.base⁻¹) :
    Column budget depth (fun mix => entry.point occurrences.lastSource 1 mix.parameter) :=
  Column.constant _ value (fun mix => entry.closing_fixed mix.parameter)

end ReciprocalReflection

end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences

end PuncturedFaces.CellMeshes.Refinement.Exteriors

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
