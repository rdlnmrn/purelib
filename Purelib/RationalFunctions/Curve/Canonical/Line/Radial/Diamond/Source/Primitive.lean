module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Period
public import Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Quadrant
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Program
import Purelib.RationalFunctions.Curve.Basic
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Data.Rat.Fraction
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Retained quadrant source primitives

Four actual source cells and their finite polynomial primitives are cached
once in the original indexed vectors. Quadrant potentials use the same
stored quarter samples; crossing the positive cut contributes precisely the
same whole-period sample, independently of any scanner interpretation.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Integration.Program.Gaussian
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Projective.Homography
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Data.Gaussian

/-- Four retained original source-cell occurrences, in counterclockwise quadrant order. -/
abbrev Cells := VectorData CellModel 4

/-- The original polynomial primitive record of each same retained source cell. -/
abbrev Bank (cells : Cells) := DependentVector fun entry : Quadrant =>
  DensePrimitive (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox

/-- Materialize the four actual cell reads from the supplied original period preparation once. -/
def cells {parameter : Rational} (source : Source parameter)
    (program : CertifiedProgram.Program periodOperations) (original : program = source.periodProgram)
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request) : Cells :=
  vectorOfFn fun entry => source.preparedCell program original prepared entry

/-- Each retained cell is the same original quarter occurrence in the supplied period cache. -/
theorem cells_get {parameter : Rational} (source : Source parameter)
    (program : CertifiedProgram.Program periodOperations) (original : program = source.periodProgram)
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request)
    (entry : Quadrant) : cells source program original prepared entry =
      source.preparedCell program original prepared entry :=
  vectorOfFn_apply _ entry

/-- Compute each original cell's finite dense primitive once, retaining all four original records. -/
def ofCells (cells : Cells) : Bank cells :=
  DependentVector.ofFn fun entry =>
    DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox

/-- Each same retained primitive is the original finite primitive of its supplied cell polynomial. -/
theorem ofCells_get (cells : Cells) (entry : Quadrant) : (ofCells cells).get entry =
    DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox :=
  DependentVector.ofFn_get _ entry

/-- Retain the four supplied period cells and materialize their original primitives once.

The dependent pair stores the actual cell bank alongside those exact
primitive records. Both collections read the same supplied preparation;
the construction does not regenerate any original source stage.
-/
def ofPrepared {parameter : Rational} (source : Source parameter)
    (program : CertifiedProgram.Program periodOperations) (original : program = source.periodProgram)
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request) :
    (actual : Cells) × Bank actual :=
  let actual := cells source program original prepared
  ⟨actual, ofCells actual⟩

/-- The computing primitive bank retains each actual original prepared cell occurrence. -/
theorem ofPrepared_cells {parameter : Rational} (source : Source parameter)
    (program : CertifiedProgram.Program periodOperations) (original : program = source.periodProgram)
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request)
    (entry : Quadrant) : (ofPrepared source program original prepared).1 entry =
      source.preparedCell program original prepared entry :=
  cells_get source program original prepared entry

/-- Every computed primitive is the exact original primitive of that same stored cell. -/
theorem ofPrepared_bank {parameter : Rational} (source : Source parameter)
    (program : CertifiedProgram.Program periodOperations) (original : program = source.periodProgram)
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request)
    (entry : Quadrant) : (ofPrepared source program original prepared).2.get entry =
      DensePrimitive.ofPolynomial
        (Cell.Primitive.displacedPolynomial ((ofPrepared source program original prepared).1 entry))
        Cell.Primitive.unitBox :=
  ofCells_get _ entry

/-- Read the stored quarter samples preceding an original bounded quadrant. -/
def preceding (entries : VectorData Cached.Basic.CachedModel 4) (entry : Quadrant) : Canonical :=
  if entry.val = 0 then 0
  else if entry.val = 1 then (entries 0).sample
  else if entry.val = 2 then (entries 0).sample + (entries 1).sample
  else (entries 0).sample + ((entries 1).sample + (entries 2).sample)

/-- The same retained local primitive increment is based at the original preceding-quarter sample sum. -/
def value {cells : Cells} (bank : Bank cells) (entries : VectorData Cached.Basic.CachedModel 4)
    (entry : Quadrant) (time : Rational) : Canonical :=
  preceding entries entry + ((bank.get entry).value.eval ⟨time, 0⟩ - (bank.get entry).value.eval 0)

/-- Every retained quadrant potential starts at its original preceding-quarter sample sum. -/
theorem value_start {cells : Cells} (bank : Bank cells) (entries : VectorData Cached.Basic.CachedModel 4)
    (entry : Quadrant) : value bank entries entry 0 = preceding entries entry := by
  change preceding entries entry + ((bank.get entry).value.eval 0 - (bank.get entry).value.eval 0) = _
  ring1

/-- The actual finite primitive increment is the same retained quarter cache's sample.

Literal provenance adopts both supplied cell and primitive caches. The
increment follows the original polynomial primitive law and genuine source
admission; it is not an assumed source-period comparison.
-/
theorem increment {parameter : Rational} (source : Source parameter)
    (program : CertifiedProgram.Program periodOperations) (original : program = source.periodProgram)
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request)
    (cells : Cells) (cells_original : ∀ entry, cells entry = source.preparedCell program original prepared entry)
    (bank : Bank cells) (bank_original : ∀ entry, bank.get entry =
      DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox)
    (entry : Quadrant) : (bank.get entry).value.eval 1 - (bank.get entry).value.eval 0 =
      (prepared.cache.model entry).sample := by
  rewrite [bank_original entry, Cell.Primitive.displacedPrimitive_increment, cells_original entry]
  exact source.preparedCell_sample program original prepared entry

/-- The actual retained quadrant potential finishes at its own quarter's stored sample increment. -/
theorem value_finish {parameter : Rational} (source : Source parameter)
    (program : CertifiedProgram.Program periodOperations) (original : program = source.periodProgram)
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request)
    (cells : Cells) (cells_original : ∀ entry, cells entry = source.preparedCell program original prepared entry)
    (bank : Bank cells) (bank_original : ∀ entry, bank.get entry =
      DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox)
    (entry : Quadrant) : value bank prepared.cache.model entry 1 =
      preceding prepared.cache.model entry + (prepared.cache.model entry).sample := by
  change preceding prepared.cache.model entry + ((bank.get entry).value.eval 1 -
    (bank.get entry).value.eval 0) = _
  exact congrArg (fun reading => preceding prepared.cache.model entry + reading)
    (increment source program original prepared cells cells_original bank bank_original entry)

/-- Every original bounded quadrant is one of the four retained coordinate positions. -/
private theorem indices : ∀ entry : Quadrant, entry = 0 ∨ entry = 1 ∨ entry = 2 ∨ entry = 3 := by decide

/-- The retained preceding-quarter reading is the ordered sum of its exact bounded original occurrences. -/
theorem preceding_eq (entries : VectorData Cached.Basic.CachedModel 4) (entry : Quadrant) :
    preceding entries entry =
      (List.ofFn (fun index : Fin entry.val =>
        (entries ⟨index.val, Nat.lt_trans index.isLt entry.isLt⟩).sample)).foldr (· + ·) 0 := by
  rcases indices entry with rfl | rfl | rfl | rfl
  · rfl
  · change (entries 0).sample = (entries 0).sample + 0
    ring1
  · change (entries 0).sample + (entries 1).sample = (entries 0).sample + ((entries 1).sample + 0)
    ring1
  · change (entries 0).sample + ((entries 1).sample + (entries 2).sample) =
      (entries 0).sample + ((entries 1).sample + ((entries 2).sample + 0))
    ring1

/-- A positive quadrant-axis transition reads the same retained period sample only at the positive cut.

All other consecutive quadrant endpoints agree exactly. The positive-cut
jump uses the supplied whole-period cache's actual sample, including the
original parameter's units and all four distinct quarter-cell records.
-/
theorem value_next {parameter : Rational} (source : Source parameter)
    (program : CertifiedProgram.Program periodOperations) (original : program = source.periodProgram)
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request)
    (cells : Cells) (cells_original : ∀ entry, cells entry = source.preparedCell program original prepared entry)
    (bank : Bank cells) (bank_original : ∀ entry, bank.get entry =
      DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox)
    (entry : Quadrant) : value bank prepared.cache.model entry 1 -
      value bank prepared.cache.model (Quadrant.next entry) 0 =
        if entry.val = 3 then prepared.cache.sample else 0 := by
  rewrite [value_finish source program original prepared cells cells_original bank bank_original entry,
    value_start]
  rcases indices entry with rfl | rfl | rfl | rfl
  · change (0 + (prepared.cache.model 0).sample) - (prepared.cache.model 0).sample = 0
    ring1
  · change ((prepared.cache.model 0).sample + (prepared.cache.model 1).sample) -
      ((prepared.cache.model 0).sample + (prepared.cache.model 1).sample) = 0
    ring1
  · change (((prepared.cache.model 0).sample + (prepared.cache.model 1).sample) +
      (prepared.cache.model 2).sample) - ((prepared.cache.model 0).sample +
      ((prepared.cache.model 1).sample + (prepared.cache.model 2).sample)) = 0
    ring1
  · change ((prepared.cache.model 0).sample + ((prepared.cache.model 1).sample +
      (prepared.cache.model 2).sample) + (prepared.cache.model 3).sample) - 0 = prepared.cache.sample
    rewrite [prepared_sample prepared]
    ring1

/-- Reversing the same quadrant-axis incidence reverses its actual retained whole-period jump. -/
theorem value_previous {parameter : Rational} (source : Source parameter)
    (program : CertifiedProgram.Program periodOperations) (original : program = source.periodProgram)
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request)
    (cells : Cells) (cells_original : ∀ entry, cells entry = source.preparedCell program original prepared entry)
    (bank : Bank cells) (bank_original : ∀ entry, bank.get entry =
      DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox)
    (entry : Quadrant) : value bank prepared.cache.model (Quadrant.next entry) 0 -
      value bank prepared.cache.model entry 1 =
        -(if entry.val = 3 then prepared.cache.sample else 0) := by
  have forward := value_next source program original prepared cells cells_original bank bank_original entry
  calc
    _ = -(value bank prepared.cache.model entry 1 -
      value bank prepared.cache.model (Quadrant.next entry) 0) := by ring1
    _ = _ := congrArg Neg.neg forward

/-- The oriented shared-axis jump in the original period units at a pair of quadrant occurrences. -/
def axisJump (period : Canonical) (first second : Quadrant) : Canonical :=
  if first.val = 3 then (if second.val = 0 then period else 0)
  else if first.val = 0 then (if second.val = 3 then -period else 0)
  else 0

/-- A shared axis viewed twice in the same original quadrant has zero source jump. -/
theorem axisJump_self (period : Canonical) (entry : Quadrant) : axisJump period entry entry = 0 := by
  rcases indices entry with rfl | rfl | rfl | rfl <;> rfl

/-- The positive successor incidence reads the period precisely at the positive cut. -/
theorem axisJump_next (period : Canonical) (entry : Quadrant) :
    axisJump period entry (Quadrant.next entry) = if entry.val = 3 then period else 0 := by
  rcases indices entry with rfl | rfl | rfl | rfl <;> rfl

/-- The reversed successor incidence reverses that same original period jump. -/
theorem axisJump_previous (period : Canonical) (entry : Quadrant) :
    axisJump period (Quadrant.next entry) entry = -(if entry.val = 3 then period else 0) := by
  rcases indices entry with rfl | rfl | rfl | rfl
  · change (0 : Canonical) = -0
    ring1
  · change (0 : Canonical) = -0
    ring1
  · change (0 : Canonical) = -0
    ring1
  · rfl

/-- Actual shared nonzero geometric endpoints derive the same retained quadrant-potential jump.

The source segments, original endpoint parameters and closed-quadrant
memberships determine their actual radial readings. Their genuine geometric
join gives either the same local reading or an oriented shared axis; the
result uses the same supplied period sample and primitive records.
-/
theorem value_join {parameter : Rational} (source : Source parameter)
    (program : CertifiedProgram.Program periodOperations) (original : program = source.periodProgram)
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request)
    (cells : Cells) (cells_original : ∀ entry, cells entry = source.preparedCell program original prepared entry)
    (bank : Bank cells) (bank_original : ∀ entry, bank.get entry =
      DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox)
    (first second : Quadrant) (start finish nextStart nextFinish : Canonical) (firstTime secondTime : Rational)
    (same : coordinates start finish firstTime = coordinates nextStart nextFinish secondTime)
    (firstContains : Quadrant.Contains first (coordinates start finish firstTime))
    (secondContains : Quadrant.Contains second (coordinates nextStart nextFinish secondTime))
    (nonzero : coordinates start finish firstTime ≠ ⟨0, 0⟩) :
    value bank prepared.cache.model first (Parameter.value (parameterMatrix first start finish) firstTime) -
      value bank prepared.cache.model second
        (Parameter.value (parameterMatrix second nextStart nextFinish) secondTime) =
      axisJump prepared.cache.sample first second := by
  rcases parameterMatrix_join first second start finish nextStart nextFinish firstTime secondTime same
      firstContains secondContains nonzero with equal | forward | backward
  · rcases equal with ⟨quadrants, reading⟩
    cases quadrants
    rewrite [reading, axisJump_self]
    ring1
  · rcases forward with ⟨quadrants, firstAt, secondAt⟩
    rewrite [firstAt, secondAt, quadrants, axisJump_next]
    exact value_next source program original prepared cells cells_original bank bank_original first
  · rcases backward with ⟨quadrants, firstAt, secondAt⟩
    rewrite [firstAt, secondAt, quadrants, axisJump_previous]
    exact value_previous source program original prepared cells cells_original bank bank_original second

/-- The same cached quarter primitive pays its actual mapped physical-cell sample discrepancy.

The four canonical cells and primitives come from the supplied original
period preparation. Genuine physical admission, original affine geometry,
actual radial matrices and the independent scanner derive the comparison;
neither a canonical interval program nor an integral/period equality is a
premise or a reconstructed cache.
-/
theorem sample_le {parameter : Rational} (canonical : Source parameter)
    (period : CertifiedProgram.Program periodOperations) (period_original : period = canonical.periodProgram)
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared period request)
    (cells : Cells)
    (cells_original : ∀ entry, cells entry = canonical.preparedCell period period_original prepared entry)
    (bank : Bank cells) (bank_original : ∀ entry, bank.get entry =
      DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox)
    (start finish : Canonical) (actual : AxisPartition 0 1 (cuts start finish))
    {cell : Interval} (member : cell ∈ actual.intervals)
    (curve : RationalCurve) (curve_original : curve = segment start finish)
    (matrix restricted : Matrix2 Rational) (minimum : Rational)
    (matrix_original : matrix = parameterMatrix (quadrant start finish cell) start finish)
    (restricted_original : restricted = Parameter.restrict matrix cell.lower cell.upper)
    (minimum_original : minimum = Radial.floor (quadrant start finish cell) start finish cell)
    (whole : RationalCurve.Turning.Prepared curve 0 1)
    (physical : RationalCurve.Turning.Prepared curve cell.lower cell.upper)
    (projected : RationalCurve.Turning.Prepared (project curve matrix) cell.lower cell.upper)
    (comparison : Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison whole.edge parameter)
    (physicalProgram : RefinementProgram)
    (physicalAdmitted : physicalProgram.Admits (physical.turningCoefficient parameter)) :
    let entry := quadrant start finish cell
    Norm.Basic.normSq ((bank.get entry).value.eval (⟨Parameter.value matrix cell.upper, 0⟩ : Canonical) -
      (bank.get entry).value.eval (⟨Parameter.value matrix cell.lower, 0⟩ : Canonical) -
        (physicalProgram.model prepared.index).integralSample) ≤
      quarterRadius
        (4 * (restricted.determinant ^ 2 / minimum ^ 4 * (canonical.programs entry).errorScale +
          physicalProgram.errorScale)) prepared.index := by
  let entry := quadrant start finish cell
  have singleton : ((canonical.programs entry).model prepared.index).cells = [cells entry] :=
    (congrArg PathModel.cells (canonical.prepared_model period period_original prepared entry).symm).trans
      ((canonical.preparedCell_original period period_original prepared entry).trans
        (congrArg (fun actual : CellModel => [actual]) (cells_original entry).symm))
  have paid (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      Norm.Basic.normSq ((cells entry).displacement *
        Purelib.Polynomial.Ascending.Gaussian.Evaluation.eval (cells entry).polynomial ⟨time, 0⟩ -
          (canonical.preparations.get entry).turningCoefficient parameter time) ≤
        (cells entry).weightedAllowance := by
    have actual := canonical.preparedCell_paid period period_original prepared entry time lower upper
    rewrite [← cells_original entry] at actual
    exact actual
  have estimate := restricted_primitive_sample_le start finish actual member curve (canonical.curves entry)
    matrix restricted minimum curve_original matrix_original restricted_original minimum_original
    (canonical.curves_eq entry) whole physical projected (canonical.preparations.get entry)
    parameter canonical.positive comparison (canonical.programs entry) physicalProgram physicalAdmitted
    prepared.index (cells entry) singleton paid
  dsimp only at estimate ⊢
  rewrite [bank_original entry]
  exact estimate

/-- The original positive-cut endpoint correction uses the same retained period units once. -/
def branchCorrection (period : Canonical) (entry : Quadrant) (time : Rational) : Canonical :=
  if entry.val = 3 then (if time = 1 then period else 0) else 0

/-- An actual quadrant terminal-to-initial incidence has precisely its original positive-cut correction jump. -/
private theorem branchCorrection_next (period : Canonical) (entry : Quadrant) :
    branchCorrection period entry 1 - branchCorrection period (Quadrant.next entry) 0 =
      if entry.val = 3 then period else 0 := by
  rcases indices entry with rfl | rfl | rfl | rfl
  · change (0 : Canonical) - 0 = 0
    ring1
  · change (0 : Canonical) - 0 = 0
    ring1
  · change (0 : Canonical) - 0 = 0
    ring1
  · change period - 0 = period
    ring1

/-- Read the retained source primitive on the included-positive-cut branch, without dividing its period units. -/
def branchValue {cells : Cells} (bank : Bank cells) {program : CertifiedProgram.Program periodOperations}
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request)
    (entry : Quadrant) (time : Rational) : Canonical :=
  value bank prepared.cache.model entry time - branchCorrection prepared.cache.sample entry time

/-- Read the same preceding quarters, primitive increment and retained period correction. -/
private theorem branchValue_readback {cells : Cells} (bank : Bank cells)
    {program : CertifiedProgram.Program periodOperations} {request : CertifiedProgram.Request}
    (prepared : program.Prepared request) (entry : Quadrant) (time : Rational) :
    branchValue bank prepared entry time = preceding prepared.cache.model entry +
      ((bank.get entry).value.eval (⟨time, 0⟩ : Canonical) - (bank.get entry).value.eval 0) -
        branchCorrection prepared.cache.sample entry time := rfl

/-- Read the original branch potential without exposing or rebuilding any primitive or period cache. -/
theorem branchValue_eq {cells : Cells} (bank : Bank cells)
    {program : CertifiedProgram.Program periodOperations} {request : CertifiedProgram.Request}
    (prepared : program.Prepared request) (entry : Quadrant) (time : Rational) :
    branchValue bank prepared entry time = preceding prepared.cache.model entry +
      ((bank.get entry).value.eval (⟨time, 0⟩ : Canonical) - (bank.get entry).value.eval 0) -
        branchCorrection prepared.cache.sample entry time :=
  branchValue_readback bank prepared entry time

/-- The actual included positive-axis initial endpoint has zero retained branch value. -/
theorem branchValue_zero {cells : Cells} (bank : Bank cells) {program : CertifiedProgram.Program periodOperations}
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request) :
    branchValue bank prepared 0 0 = 0 := by
  dsimp only [branchValue]
  rewrite [value_start]
  change (0 : Canonical) - 0 = 0
  ring1

/-- Both actual views of every original canonical shared axis have the same retained branch source value. -/
theorem branchValue_next {parameter : Rational} (source : Source parameter)
    (program : CertifiedProgram.Program periodOperations) (original : program = source.periodProgram)
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request)
    (cells : Cells) (cells_original : ∀ entry, cells entry = source.preparedCell program original prepared entry)
    (bank : Bank cells) (bank_original : ∀ entry, bank.get entry =
      DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox)
    (entry : Quadrant) : branchValue bank prepared entry 1 = branchValue bank prepared (Quadrant.next entry) 0 := by
  have values := value_next source program original prepared cells cells_original bank bank_original entry
  have corrections := branchCorrection_next prepared.cache.sample entry
  change value bank prepared.cache.model entry 1 - branchCorrection prepared.cache.sample entry 1 =
    value bank prepared.cache.model (Quadrant.next entry) 0 -
      branchCorrection prepared.cache.sample (Quadrant.next entry) 0
  calc
    _ = (value bank prepared.cache.model entry 1 -
        value bank prepared.cache.model (Quadrant.next entry) 0) -
      (branchCorrection prepared.cache.sample entry 1 -
        branchCorrection prepared.cache.sample (Quadrant.next entry) 0) +
      (value bank prepared.cache.model (Quadrant.next entry) 0 -
        branchCorrection prepared.cache.sample (Quadrant.next entry) 0) := by ring1
    _ = _ := by rewrite [values, corrections]; ring1

/-- Actual shared nonzero original geometric endpoints derive equal retained branch source readings.

The same original radial parameter matrices determine the two readings.
The derived geometric endpoint cases adopt the same primitive records and
period cache, including a positive-axis cut, its reversal or a non-axis join.
-/
theorem branchValue_join {parameter : Rational} (source : Source parameter)
    (program : CertifiedProgram.Program periodOperations) (original : program = source.periodProgram)
    {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request)
    (cells : Cells) (cells_original : ∀ entry, cells entry = source.preparedCell program original prepared entry)
    (bank : Bank cells) (bank_original : ∀ entry, bank.get entry =
      DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox)
    (first second : Quadrant) (start finish nextStart nextFinish : Canonical) (firstTime secondTime : Rational)
    (same : coordinates start finish firstTime = coordinates nextStart nextFinish secondTime)
    (firstContains : Quadrant.Contains first (coordinates start finish firstTime))
    (secondContains : Quadrant.Contains second (coordinates nextStart nextFinish secondTime))
    (nonzero : coordinates start finish firstTime ≠ ⟨0, 0⟩) :
    branchValue bank prepared first (Parameter.value (parameterMatrix first start finish) firstTime) =
      branchValue bank prepared second (Parameter.value (parameterMatrix second nextStart nextFinish) secondTime) := by
  rcases parameterMatrix_join first second start finish nextStart nextFinish firstTime secondTime same
      firstContains secondContains nonzero with equal | forward | backward
  · rcases equal with ⟨quadrants, reading⟩
    cases quadrants
    exact congrArg (branchValue bank prepared first) reading
  · rcases forward with ⟨quadrants, firstAt, secondAt⟩
    rewrite [firstAt, secondAt, quadrants]
    exact branchValue_next source program original prepared cells cells_original bank bank_original first
  · rcases backward with ⟨quadrants, firstAt, secondAt⟩
    rewrite [firstAt, secondAt, quadrants]
    exact (branchValue_next source program original prepared cells cells_original bank bank_original second).symm

/-- The original opaque correction has its literal finite branch equation. -/
private theorem branchCorrection_readback (period : Canonical) (entry : Quadrant) (time : Rational) :
    branchCorrection period entry time = if entry.val = 3 then (if time = 1 then period else 0) else 0 := rfl

/-- The retained cut correction reads the original bounded quadrant and terminal parameter exactly. -/
theorem branchCorrection_eq (period : Canonical) (entry : Quadrant) (time : Rational) :
    branchCorrection period entry time = if entry.val = 3 then (if time = 1 then period else 0) else 0 :=
  branchCorrection_readback period entry time

/-- Each same cached local primitive increment separates into its branch difference and actual cut correction. -/
theorem branchValue_increment {cells : Cells} (bank : Bank cells)
    {program : CertifiedProgram.Program periodOperations} {request : CertifiedProgram.Request}
    (prepared : CertifiedProgram.Program.Prepared program request) (entry : Quadrant) (first last : Rational) :
    (bank.get entry).value.eval (⟨last, 0⟩ : Canonical) -
        (bank.get entry).value.eval (⟨first, 0⟩ : Canonical) =
      branchValue bank prepared entry last - branchValue bank prepared entry first +
        (branchCorrection prepared.cache.sample entry last - branchCorrection prepared.cache.sample entry first) := by
  dsimp only [branchValue, value]
  ring1

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive
