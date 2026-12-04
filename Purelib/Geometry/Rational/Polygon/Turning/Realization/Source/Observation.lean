module

public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Program.Word
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Data.List.Flatten
import Purelib.RationalFunctions.Curve.Turning.Program

/-!
# Saved source observations of original coordinate realizations

The exact dependent view retains the same original source tables, radial
cell rows, program and head banks, occurrence word and both whole folds.
Its canonical reading is derived from their genuine constructors and the
independent original scanner.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Turning.Realization.Sources

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Line.Radial
open Line.Radial.Diamond.Source
open Line.Radial.Diamond.Source.Primitive
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive

variable {parameter : Rational} {positive : 0 < parameter} {Item : Type} {turns : Item → Lifted parameter}
  {base : Direction parameter} {entries : List Item}

set_option genInjectivity false in
/-- Saved source observations retain the exact original tables and all already materialized row and whole folds.

The structure contains constructor readbacks for the original preparations,
independent scans and cell rows, followed by the actual program/head
occurrences and their two whole observations. It contains no canonical
reading, source integral, desired count or winding premise.
-/
structure Observation (original : Realization positive turns base entries) (sources : Sources original)
    (count : Nat) (countOriginal : count = entries.length) where
  /-- The same supplied original rational-curve table. -/
  curves : VectorData RationalCurve entries.length
  /-- Each retained curve entry matches the original realization source curve. -/
  curves_eq : ∀ entry, curves entry = curve original sources entry
  /-- The same supplied complete original preparation table. -/
  whole : DependentVector fun entry => Prepared (curves entry) 0 1
  /-- Each retained whole preparation matches the cast original preparation. -/
  whole_eq : ∀ entry, whole.get entry = (prepared original sources entry).cast (curves_eq entry).symm
  /-- The same retained independent original line-scanner table. -/
  comparisons : DependentVector fun entry => Comparison (whole.get entry).edge parameter
  /-- The retained scanner table agrees with its original construction over the supplied whole preparations. -/
  comparisons_eq :
    comparisons = comparisonTable original sources count countOriginal curves curves_eq whole whole_eq
  /-- The same retained original ordered partition table. -/
  partitions : DependentVector fun entry => AxisPartition 0 1
    (cuts (point (initial original sources entry)) (point (terminal original sources entry)))
  /-- Each retained partition entry matches the original realization source partition. -/
  partitions_eq : ∀ entry, partitions.get entry = partition original sources entry
  /-- The same original admitted cell rows at their actual curve and partition indices. -/
  cells : DependentVector fun entry => CellPrograms (curves entry)
    (point (initial original sources entry)) (point (terminal original sources entry)) parameter
      (partitions.get entry)
  /-- The retained cell table agrees with its original construction over the supplied curves and partitions. -/
  cells_eq : cells = cellTable original sources count countOriginal curves curves_eq partitions partitions_eq
  /-- The same retained original radial matrix rows. -/
  matrices : DependentVector fun entry => VectorData (Matrix2 Rational) (partitions.get entry).count
  /-- The retained radial matrix rows agree with the cell-table matrix rows. -/
  matrices_eq : matrices = CellPrograms.matrixRows cells
  /-- The same retained original restricted matrix rows. -/
  restricted : DependentVector fun entry => VectorData (Matrix2 Rational) (partitions.get entry).count
  /-- The retained restricted matrix rows agree with the cell-table restriction rows. -/
  restricted_eq : restricted = CellPrograms.restrictionRows cells
  /-- The same retained original radial floor rows. -/
  minimum : DependentVector fun entry => VectorData Rational (partitions.get entry).count
  /-- The retained radial floor rows agree with the cell-table minimum rows. -/
  minimum_eq : minimum = CellPrograms.minimumRows cells
  /-- The same retained original restricted physical preparations. -/
  physical : DependentVector fun entry => DependentVector fun cell : Fin (partitions.get entry).count =>
    Prepared (curves entry) (cellAt (partitions.get entry) cell).lower
      (cellAt (partitions.get entry) cell).upper
  /-- The retained physical preparation rows agree with the cell-table physical rows. -/
  physical_eq : physical = CellPrograms.physicalRows cells
  /-- The supplied independent projected preparations beside their same matrix rows. -/
  projected : DependentVector fun entry => DependentVector fun cell : Fin (partitions.get entry).count =>
    Prepared (project (curves entry) ((matrices.get entry) cell))
      (cellAt (partitions.get entry) cell).lower (cellAt (partitions.get entry) cell).upper
  /-- The retained projected preparation rows agree with the cell-table projection rows. -/
  projected_eq : projected = CellPrograms.projectionRows cells matrices (fun entry cell =>
    (congrArg (fun row => row cell)
      ((congrArg (fun rows => rows.get entry) matrices_eq).trans
        (CellPrograms.matrixRows_get cells entry))).trans
          (CellPrograms.matrices_get (cells.get entry) cell))
  /-- The same retained original admitted source-program rows. -/
  programs : DependentVector fun entry => VectorData RefinementProgram (partitions.get entry).count
  /-- The retained source-program rows agree with the cell-table program rows. -/
  programs_eq : programs = CellPrograms.programRows cells
  /-- The same already completed original output-head rows. -/
  heads : DependentVector fun entry => VectorData CoherentNamed (partitions.get entry).count
  /-- The retained output-head rows agree with the cell-table head rows. -/
  heads_eq : heads = CellPrograms.headRows cells
  /-- The same actual original ordered bounded cell-occurrence word. -/
  occurrences : List (CellOccurrence (point := point) (starts := initial original sources)
    (finishes := terminal original sources) partitions)
  /-- The retained occurrence word agrees with the partition-indexed word cells. -/
  occurrences_eq : occurrences = wordCells partitions original.positions
  /-- The same supplied whole source output and geometric folds. -/
  folds : CoherentNamed × GeometricApproximation
  /-- The retained whole output fold equals the output sum over the occurrence word. -/
  folds_output : folds.1 = RefinementProgram.outputSum
    (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2)
  /-- The retained whole geometric fold equals the geometric sum over the occurrence word. -/
  folds_geometric : folds.2 = RefinementProgram.geometricSum
    (occurrences.map fun occurrence => (programs.get occurrence.1) occurrence.2)

namespace Observation

variable {original : Realization positive turns base entries} {sources : Sources original}
  {count : Nat} {countOriginal : count = entries.length}

/-- Adopt the complete same source tables, row views, occurrences and whole folds at their exact original indices.

Every argument is an already retained value beside its true original
constructor readback. The operation only forms their dependent tuple;
no curve, preparation, scan, program, head or fold is reconstructed.
-/
@[expose] def ofCaches
    (curves : {value : VectorData RationalCurve entries.length //
      ∀ entry, value entry = curve original sources entry})
    (whole : {value : DependentVector fun entry => Prepared (curves.val entry) 0 1 //
      ∀ entry, value.get entry = (prepared original sources entry).cast (curves.property entry).symm})
    (comparisons : {value : DependentVector fun entry => Comparison (whole.val.get entry).edge parameter //
      value = comparisonTable original sources count countOriginal curves.val curves.property whole.val whole.property})
    (partitions : {value : DependentVector fun entry => AxisPartition 0 1
      (cuts (point (initial original sources entry)) (point (terminal original sources entry))) //
      ∀ entry, value.get entry = partition original sources entry})
    (cells : {value : DependentVector fun entry => CellPrograms (curves.val entry)
      (point (initial original sources entry)) (point (terminal original sources entry)) parameter
        (partitions.val.get entry) //
      value = cellTable original sources count countOriginal curves.val curves.property partitions.val
        partitions.property})
    (matrices : {value : DependentVector fun entry => VectorData (Matrix2 Rational) (partitions.val.get entry).count //
      value = CellPrograms.matrixRows cells.val})
    (restricted : {value : DependentVector fun entry =>
      VectorData (Matrix2 Rational) (partitions.val.get entry).count //
      value = CellPrograms.restrictionRows cells.val})
    (minimum : {value : DependentVector fun entry => VectorData Rational (partitions.val.get entry).count //
      value = CellPrograms.minimumRows cells.val})
    (physical : {value : DependentVector fun entry => DependentVector fun cell : Fin (partitions.val.get entry).count =>
      Prepared (curves.val entry) (cellAt (partitions.val.get entry) cell).lower
        (cellAt (partitions.val.get entry) cell).upper // value = CellPrograms.physicalRows cells.val})
    (projected : {value : DependentVector fun entry =>
      DependentVector fun cell : Fin (partitions.val.get entry).count =>
        Prepared (project (curves.val entry) ((matrices.val.get entry) cell))
          (cellAt (partitions.val.get entry) cell).lower (cellAt (partitions.val.get entry) cell).upper //
      value = CellPrograms.projectionRows cells.val matrices.val (fun entry cell =>
        (congrArg (fun row => row cell)
          ((congrArg (fun rows => rows.get entry) matrices.property).trans
            (CellPrograms.matrixRows_get cells.val entry))).trans
              (CellPrograms.matrices_get (cells.val.get entry) cell))})
    (programs : {value : DependentVector fun entry => VectorData RefinementProgram (partitions.val.get entry).count //
      value = CellPrograms.programRows cells.val})
    (heads : {value : DependentVector fun entry => VectorData CoherentNamed (partitions.val.get entry).count //
      value = CellPrograms.headRows cells.val})
    (occurrences : {value : List (CellOccurrence (point := point)
      (starts := initial original sources) (finishes := terminal original sources) partitions.val) //
      value = wordCells partitions.val original.positions})
    (folds : {value : CoherentNamed × GeometricApproximation //
      value.1 = RefinementProgram.outputSum
        (occurrences.val.map fun occurrence => (programs.val.get occurrence.1) occurrence.2) ∧
      value.2 = RefinementProgram.geometricSum
        (occurrences.val.map fun occurrence => (programs.val.get occurrence.1) occurrence.2)})
    : Observation original sources count countOriginal :=
  ⟨curves.val, curves.property, whole.val, whole.property, comparisons.val, comparisons.property,
    partitions.val, partitions.property, cells.val, cells.property, matrices.val, matrices.property,
    restricted.val, restricted.property, minimum.val, minimum.property, physical.val, physical.property,
    projected.val, projected.property, programs.val, programs.property, heads.val, heads.property,
    occurrences.val, occurrences.property, folds.val, folds.property.1, folds.property.2⟩

/-- Every saved program occurrence is the same admitted entry of its retained original cell row. -/
theorem programs_original (actual : Observation original sources count countOriginal)
    (entry : Fin entries.length) (cell : Fin (actual.partitions.get entry).count) :
    ((actual.programs.get entry) cell) = CellPrograms.programs (source := actual.curves entry)
      (first := point (initial original sources entry)) (last := point (terminal original sources entry))
      (parameter := parameter) (actual := actual.partitions.get entry) (actual.cells.get entry) cell := by
  have table := congrArg
    (fun rows : DependentVector (fun entry => VectorData RefinementProgram (actual.partitions.get entry).count) =>
      (rows.get entry) cell) actual.programs_eq
  have row := congrArg (fun row : VectorData RefinementProgram (actual.partitions.get entry).count => row cell)
    (CellPrograms.programRows_get (curves := actual.curves)
      (first := fun entry => point (initial original sources entry))
      (last := fun entry => point (terminal original sources entry))
      (parameter := parameter) (partitions := actual.partitions) actual.cells entry)
  exact table.trans row

/-- Every saved row word reads the exact ordered programmes of the same original source-cell bank.

All original curve, partition and admitted-cell cache indices remain
retained. The readback consumes only the saved table constructor equations
and the original programme projections.
-/
theorem row_word (actual : Observation original sources count countOriginal) (entry : Fin entries.length) :
    List.ofFn (fun cell : Fin (actual.partitions.get entry).count => (actual.programs.get entry) cell) =
    List.ofFn (fun cell : Fin (partition original sources entry).count =>
      CellPrograms.program (Sources.cells original sources entry) cell) := by
  have programs : List.ofFn (fun cell : Fin (actual.partitions.get entry).count =>
      (actual.programs.get entry) cell) =
      List.ofFn (fun cell : Fin (actual.partitions.get entry).count =>
        CellPrograms.program (actual.cells.get entry) cell) :=
    Purelib.Data.List.OfFn.Basic.ofFn_congr (fun cell =>
      (actual.programs_original entry cell).trans (CellPrograms.programs_get _ cell))
  have cache := congrArg (fun rows : DependentVector fun index => CellPrograms (actual.curves index)
      (point (initial original sources index)) (point (terminal original sources index)) parameter
      (actual.partitions.get index) =>
    List.ofFn (fun cell : Fin (actual.partitions.get entry).count => CellPrograms.program (rows.get entry) cell))
      actual.cells_eq
  exact programs.trans (cache.trans (cellTable_word original sources count countOriginal
    actual.curves actual.curves_eq actual.partitions actual.partitions_eq entry))

/-- The complete saved programme word reads the same original source rows in their exact retained occurrence order.

Every radial cell remains bounded by its own original partition. Repeated
edge occurrences remain repeated, and only exact table/index equations
transport the supplied complete word; no programme or fold is recomputed.
-/
theorem word_original (actual : Observation original sources count countOriginal) :
    (actual.occurrences.map fun occurrence => (actual.programs.get occurrence.1) occurrence.2) =
    original.positions.flatMap (fun entry => List.ofFn
      (fun cell : Fin (partition original sources entry).count =>
        CellPrograms.program (Sources.cells original sources entry) cell)) := by
  let sizes (entry : Fin entries.length) : Nat := (actual.partitions.get entry).count
  let programs : DependentVector fun entry => VectorData RefinementProgram (sizes entry) := actual.programs
  let rows : VectorData (List RefinementProgram) entries.length :=
    Purelib.Data.Vector.Basic.vectorOfFn fun entry => List.ofFn fun cell => (programs.get entry) cell
  let occurrences : List ((entry : Fin entries.length) × Fin (sizes entry)) := actual.occurrences
  have inventory : occurrences = original.positions.flatMap (fun entry =>
      List.ofFn fun cell : Fin (sizes entry) => (⟨entry, cell⟩ : (entry : Fin entries.length) × Fin (sizes entry))) :=
    actual.occurrences_eq.trans
      (wordCells_eq (point := point) (starts := initial original sources) (finishes := terminal original sources)
        actual.partitions original.positions)
  have mapped := Prepared.partition_word_inventory sizes programs rows
    (fun entry => Purelib.Data.Vector.Basic.vectorOfFn_apply _ entry) original.positions occurrences inventory
  have rowRead (entry : Fin entries.length) : rows entry = List.ofFn
      (fun cell : Fin (partition original sources entry).count =>
        CellPrograms.program (Sources.cells original sources entry) cell) :=
    (Purelib.Data.Vector.Basic.vectorOfFn_apply _ entry).trans (actual.row_word entry)
  exact mapped.trans (Purelib.Data.List.Flatten.flatMap_congr_direct _ _ original.positions
    (fun entry _ => rowRead entry))

/-- Every saved physical occurrence is its complete retained original cell preparation. -/
theorem physical_original (actual : Observation original sources count countOriginal)
    (entry : Fin entries.length) (cell : Fin (actual.partitions.get entry).count) :
    (actual.physical.get entry).get cell = (CellPrograms.physicals (source := actual.curves entry)
      (first := point (initial original sources entry)) (last := point (terminal original sources entry))
      (parameter := parameter) (actual := actual.partitions.get entry) (actual.cells.get entry)).get cell := by
  have table := congrArg
    (fun rows : DependentVector (fun entry => DependentVector (fun cell : Fin (actual.partitions.get entry).count =>
      Prepared (actual.curves entry) (cellAt (actual.partitions.get entry) cell).lower
        (cellAt (actual.partitions.get entry) cell).upper)) => (rows.get entry).get cell)
    actual.physical_eq
  have row := congrArg (fun row : DependentVector (fun cell : Fin (actual.partitions.get entry).count =>
      Prepared (actual.curves entry) (cellAt (actual.partitions.get entry) cell).lower
        (cellAt (actual.partitions.get entry) cell).upper) => row.get cell)
    (CellPrograms.physicalRows_get (curves := actual.curves)
      (first := fun entry => point (initial original sources entry))
      (last := fun entry => point (terminal original sources entry))
      (parameter := parameter) (partitions := actual.partitions) actual.cells entry)
  exact table.trans row

/-- Every completed saved head belongs to the same retained original program occurrence. -/
theorem heads_original (actual : Observation original sources count countOriginal)
    (entry : Fin entries.length) (cell : Fin (actual.partitions.get entry).count) :
    (actual.heads.get entry) cell = ((actual.programs.get entry) cell).output := by
  have table := congrArg
    (fun rows : DependentVector (fun entry => VectorData CoherentNamed (actual.partitions.get entry).count) =>
      (rows.get entry) cell) actual.heads_eq
  have row := congrArg (fun row : VectorData CoherentNamed (actual.partitions.get entry).count => row cell)
    (CellPrograms.headRows_get (curves := actual.curves)
      (first := fun entry => point (initial original sources entry))
      (last := fun entry => point (terminal original sources entry))
      (parameter := parameter) (partitions := actual.partitions) actual.cells entry)
  exact table.trans (row.trans ((CellPrograms.heads_original (source := actual.curves entry)
      (first := point (initial original sources entry)) (last := point (terminal original sources entry))
      (parameter := parameter) (actual := actual.partitions.get entry) (actual.cells.get entry) cell).trans
    (congrArg RefinementProgram.output (programs_original actual entry cell)).symm))

/-- Read the genuine turning coefficient of the same retained original physical source cell. -/
@[expose] def coefficient (actual : Observation original sources count countOriginal)
    (entry : Fin entries.length) (cell : Fin (actual.partitions.get entry).count) : Rational → Canonical :=
  ((actual.physical.get entry).get cell).turningCoefficient parameter

/-- The named coefficient reads the same retained physical preparation at every actual parameter. -/
theorem coefficient_apply (actual : Observation original sources count countOriginal)
    (entry : Fin entries.length) (cell : Fin (actual.partitions.get entry).count) (time : Rational) :
    coefficient actual entry cell time =
      ((actual.physical.get entry).get cell).turningCoefficient parameter time := rfl

/-- The saved program admits the coefficient of its same retained original physical preparation. -/
theorem admitted (actual : Observation original sources count countOriginal)
    (entry : Fin entries.length) (cell : Fin (actual.partitions.get entry).count) :
    ((actual.programs.get entry) cell).Admits (coefficient actual entry cell) := by
  let originalCoefficient :=
    ((CellPrograms.physicals (source := actual.curves entry)
      (first := point (initial original sources entry)) (last := point (terminal original sources entry))
      (parameter := parameter) (actual := actual.partitions.get entry)
      (actual.cells.get entry)).get cell).turningCoefficient parameter
  have retained : (CellPrograms.programs (source := actual.curves entry)
      (first := point (initial original sources entry)) (last := point (terminal original sources entry))
      (parameter := parameter) (actual := actual.partitions.get entry) (actual.cells.get entry) cell).Admits
        originalCoefficient :=
    CellPrograms.programs_admitted (source := actual.curves entry)
      (first := point (initial original sources entry)) (last := point (terminal original sources entry))
      (parameter := parameter) (actual := actual.partitions.get entry) (actual.cells.get entry) cell
  have adopted : ((actual.programs.get entry) cell).Admits originalCoefficient :=
    Eq.ndrec (motive := fun program : RefinementProgram => program.Admits originalCoefficient)
      retained (programs_original actual entry cell).symm
  have physical := physical_original actual entry cell
  exact adopted.congr (fun time _ _ =>
    (congrArg (fun prepared : Prepared (actual.curves entry)
      (cellAt (actual.partitions.get entry) cell).lower (cellAt (actual.partitions.get entry) cell).upper =>
        prepared.turningCoefficient parameter time) physical.symm).trans
          (coefficient_apply actual entry cell time).symm)

/-- The retained source-program table and actual independent scans derive their canonical endpoint and period reading.

Both endpoint observations retain their true included-cut normalizations.
The same original source preparations and cell admissions discharge the
physical comparison, and the original scanner supplies its full integer
count, including arbitrary complete circuits.
-/
def reading (actual : Observation original sources count countOriginal)
    (canonical : Diamond.Source parameter)
    (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (first : Endpoint.Observation canonical period base)
    (last : Endpoint.Observation canonical period original.terminal) :
    Endpoint.Reading actual.folds.1 first.fold.1 last.fold.1 period.1
      (wordCrossings actual.comparisons original.positions) := by
  have curvesOriginal entry : actual.curves entry =
      Line.segment (point (initial original sources entry)) (point (terminal original sources entry)) :=
    (actual.curves_eq entry).trans (curve_endpoints original sources entry)
  have phaseRead (phase : Direction parameter) : phase.value = Direction.normalizedPair
      (⟨(point phase).re, (point phase).im⟩ : Purelib.Algebra.Quadratic.Pair Rational parameter) :=
    (congrArg Direction.value (Direction.ofPair_value phase)).symm
  have observed := CellPrograms.word_output_equivalent_of_prefixes count countOriginal canonical
    canonical.periodProgram rfl point (initial original sources) (terminal original sources)
    actual.curves curvesOriginal actual.whole actual.comparisons actual.partitions actual.matrices actual.restricted
    actual.minimum actual.cells
    (fun entry => congrArg (fun rows => rows.get entry) actual.matrices_eq)
    (fun entry => congrArg (fun rows => rows.get entry) actual.restricted_eq)
    (fun entry => congrArg (fun rows => rows.get entry) actual.minimum_eq)
    actual.physical actual.projected actual.programs
    (fun entry => congrArg (fun rows => rows.get entry) actual.physical_eq)
    (fun entry => congrArg (fun rows => rows.get entry) actual.programs_eq)
    (path original sources) actual.occurrences actual.occurrences_eq
    actual.folds.2 actual.folds_geometric base original.terminal
    first.initial last.initial base.nonzero original.terminal.nonzero (phaseRead base) (phaseRead original.terminal)
    first.raw last.raw period first.fold last.fold first.raw_geometric last.raw_geometric periodGeometric
    first.fold_eq last.fold_eq actual.heads
    (fun entry => congrArg (fun rows => rows.get entry) actual.heads_eq)
    quarterHeads quartersOriginal first.head last.head first.head_eq last.head_eq actual.folds.1
    actual.folds_output first.raw_output last.raw_output periodOutput
  exact observed

/-- Derive the canonical source reading at supplied exact scalar fold and scanner readbacks.

The source, endpoint and cut values are the same retained observations.
Their defining equations transport the already derived comparison without
unfolding any original chart, source table or closed geometric realization.
-/
def reading_ofFolds (actual : Observation original sources count countOriginal)
    (canonical : Diamond.Source parameter)
    (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (first : Endpoint.Observation canonical period base)
    (last : Endpoint.Observation canonical period original.terminal)
    (output start finish : CoherentNamed) (cuts : Int)
    (outputOriginal : actual.folds.1 = output) (startOriginal : first.fold.1 = start)
    (finishOriginal : last.fold.1 = finish)
    (cutsOriginal : wordCrossings actual.comparisons original.positions = cuts) :
    Endpoint.Reading output start finish period.1 cuts := by
  cases outputOriginal
  cases startOriginal
  cases finishOriginal
  cases cutsOriginal
  exact reading actual canonical period periodOutput periodGeometric quarterHeads quartersOriginal first last

/-- The actual source-table scanner fold reads the same original realization's complete crossing cache. -/
theorem crossings_eq (actual : Observation original sources count countOriginal) :
    wordCrossings actual.comparisons original.positions = original.chain.crossings := by
  rewrite [show actual.comparisons = comparisonTable original sources count countOriginal actual.curves
    actual.curves_eq actual.whole actual.whole_eq from actual.comparisons_eq]
  exact (Primitive.wordCrossings_eq _ _).trans
    ((comparisonTable_crossings original sources count countOriginal actual.curves actual.curves_eq
      actual.whole actual.whole_eq).trans (Realization.Sources.crossings_eq original sources))

/-- Materialize the missing complete source observations from the same retained original source bank and count.

Each original table, radial row view, program/head bank and occurrence word
is computed once. The whole output and geometric folds consume those same
retained programs and heads; exact constructor equations retain all indices.
No source reading, count balance or endpoint identification is an input.
-/
def prepare (original : Realization positive turns base entries) (sources : Sources original)
    (count : Nat) (countOriginal : count = entries.length) :
    Observation original sources count countOriginal :=
  let curves := curveTable original sources count countOriginal
  have curvesOriginal := curveTable_get original sources count countOriginal
  let whole := preparationTable original sources count countOriginal curves curvesOriginal
  have wholeOriginal := preparationTable_get original sources count countOriginal curves curvesOriginal
  let comparisons := comparisonTable original sources count countOriginal curves curvesOriginal whole wholeOriginal
  let partitions := partitionTable original sources count countOriginal
  have partitionsOriginal := partitionTable_get original sources count countOriginal
  let cells := cellTable original sources count countOriginal curves curvesOriginal partitions partitionsOriginal
  let matrices := CellPrograms.matrixRows cells
  let restricted := CellPrograms.restrictionRows cells
  let minimum := CellPrograms.minimumRows cells
  let physical := CellPrograms.physicalRows cells
  have matricesOriginal (entry : Fin entries.length) (cell : Fin (partitions.get entry).count) :
      (matrices.get entry) cell = CellPrograms.matrix (cells.get entry) cell := by
    change ((CellPrograms.matrixRows cells).get entry) cell = _
    rewrite [CellPrograms.matrixRows_get]
    exact CellPrograms.matrices_get _ cell
  let projected := CellPrograms.projectionRows cells matrices matricesOriginal
  let programs := CellPrograms.programRows cells
  let heads := CellPrograms.headRows cells
  have headsOriginal (entry : Fin entries.length) (cell : Fin (partitions.get entry).count) :
      (heads.get entry) cell = ((programs.get entry) cell).output := by
    change ((CellPrograms.headRows cells).get entry) cell =
      (((CellPrograms.programRows cells).get entry) cell).output
    rewrite [CellPrograms.headRows_get, CellPrograms.programRows_get]
    exact CellPrograms.heads_original _ cell
  let occurrences := wordCells (point := point) (starts := initial original sources)
    (finishes := terminal original sources) partitions original.positions
  let folds := CellPrograms.wordFolds (partitions := partitions) programs heads occurrences
  ofCaches (original := original) (sources := sources) (count := count) (countOriginal := countOriginal)
    ⟨curves, curvesOriginal⟩ ⟨whole, wholeOriginal⟩ ⟨comparisons, rfl⟩ ⟨partitions, partitionsOriginal⟩
    ⟨cells, rfl⟩ ⟨matrices, rfl⟩ ⟨restricted, rfl⟩ ⟨minimum, rfl⟩ ⟨physical, rfl⟩
    ⟨projected, rfl⟩ ⟨programs, rfl⟩ ⟨heads, rfl⟩ ⟨occurrences, rfl⟩
    ⟨folds, CellPrograms.wordFolds_output (partitions := partitions) programs heads headsOriginal occurrences,
      CellPrograms.wordFolds_geometric (partitions := partitions) programs heads occurrences⟩

/-- Read each saved comparison's complete independent signed count and lifted turn.

The readback uses the same original comparison table and retained
preparations. It preserves the original scanner owner at each bounded
occurrence without reconstructing any comparison or radial source.
-/
theorem comparison_readings (actual : Observation original sources count countOriginal)
    (entry : Fin entries.length) :
    (actual.comparisons.get entry).traversal.crossings =
      (comparison original sources entry).traversal.crossings ∧
    (actual.comparisons.get entry).traversal.turn =
      (comparison original sources entry).traversal.turn := by
  have table := congrArg (fun comparisons : DependentVector fun index =>
      Comparison (actual.whole.get index).edge parameter => comparisons.get entry) actual.comparisons_eq
  have retained := comparisonTable_readings original sources count countOriginal actual.curves
    actual.curves_eq actual.whole actual.whole_eq entry
  exact ⟨(congrArg (fun scan : Comparison (actual.whole.get entry).edge parameter =>
    scan.traversal.crossings) table).trans retained.1,
    (congrArg (fun scan : Comparison (actual.whole.get entry).edge parameter =>
      scan.traversal.turn) table).trans retained.2⟩

end Observation

end Purelib.Geometry.Rational.Polygon.Turning.Realization.Sources
