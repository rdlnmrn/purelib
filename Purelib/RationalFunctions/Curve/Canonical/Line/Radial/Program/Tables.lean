module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Program.Cells

import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Projection
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.RationalFunctions.Curve.Turning

/-!
# Radial cell programme tables

Adopt original radial-cell program banks through their retained matrix, preparation and programme columns.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial

open Purelib.Data
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Projective.Homography
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)

namespace CellPrograms

open Purelib.Polynomial.Ascending.Rational

section TableViews

open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

variable {count : Nat} {sources : VectorData RationalCurve count} {firsts lasts : Fin count → Canonical}
variable {parameter : Rational}
variable {parts : DependentVector fun index : Fin count => AxisPartition 0 1 (cuts (firsts index) (lasts index))}
variable (banks : DependentVector fun index : Fin count =>
  CellPrograms (sources index) (firsts index) (lasts index) parameter (parts.get index))

/-- Matrix columns retain the complete original outer array and each original radial matrix table. -/
abbrev MatrixColumns :=
  {value : DependentVector fun index : Fin count => VectorData (Matrix2 Rational) (parts.get index).count //
    ∀ index, value.get index = matrices (banks.get index)}

/-- Restriction columns retain the complete original outer array and each actual affine restriction table. -/
abbrev RestrictionColumns :=
  {value : DependentVector fun index : Fin count => VectorData (Matrix2 Rational) (parts.get index).count //
    ∀ index, value.get index = restrictions (banks.get index)}

/-- Minimum columns retain the complete original outer array and each actual denominator-floor table. -/
abbrev MinimumColumns :=
  {value : DependentVector fun index : Fin count => VectorData Rational (parts.get index).count //
    ∀ index, value.get index = minima (banks.get index)}

/-- Physical columns retain the original outer array and all complete cell preparations. -/
abbrev PhysicalColumns :=
  {value : DependentVector fun index : Fin count => DependentVector fun cell : Fin (parts.get index).count =>
    Prepared (sources index) (cellAt (parts.get index) cell).lower (cellAt (parts.get index) cell).upper //
    ∀ index, value.get index = physicals (banks.get index)}

/-- Projected columns retain their original preparations beside the actual supplied matrix columns.

Only the genuine per-row matrix equation transports projected curve
indices. No matrix, projection, derivative or preparation factory is part
of this exact retained-cache certificate.
-/
abbrev ProjectionColumns (matrix : MatrixColumns banks) :=
  {value : DependentVector fun index : Fin count => DependentVector fun cell : Fin (parts.get index).count =>
    Prepared (project (sources index) ((matrix.val.get index) cell))
      (cellAt (parts.get index) cell).lower (cellAt (parts.get index) cell).upper //
    ∀ index, value.get index = projections (banks.get index) (matrix.val.get index) (fun cell =>
      (congrArg (fun table : VectorData (Matrix2 Rational) (parts.get index).count => table cell)
        (matrix.property index)).trans (matrices_get (banks.get index) cell))}

/-- Programme columns retain the exact outer programme object and each original admitted programme table. -/
abbrev ProgramColumns :=
  {value : DependentVector fun index : Fin count => VectorData RefinementProgram (parts.get index).count //
    ∀ index, value.get index = programs (banks.get index)}

set_option genInjectivity false in
/-- Six retained columns keep the same original finite radial-bank family as their parent.

The nominal structure retains all six outer column arrays and their per-row
provenance. Programme columns remain explicit data beside their equations,
preserving original observation indices. The programme column retains its
original programmes; no observation, controller, scan or source comparison is
added.
-/
structure Tables where
  /-- The retained outer radial-matrix column and its per-row provenance. -/
  matrixColumn : MatrixColumns banks
  /-- The retained outer affine-restriction column and its per-row provenance. -/
  restrictionColumn : RestrictionColumns banks
  /-- The retained outer denominator-floor column and its per-row provenance. -/
  minimumColumn : MinimumColumns banks
  /-- The retained outer physical-preparation column and its per-row provenance. -/
  physicalColumn : PhysicalColumns banks
  /-- The retained outer projected-preparation column indexed by the retained matrix column. -/
  projectionColumn : ProjectionColumns banks matrixColumn
  /-- The retained outer admitted-programme column and its per-row provenance. -/
  programColumn : ProgramColumns banks

namespace Tables

/-- Adopt all six supplied outer columns with their complete original radial-bank provenance. -/
def ofCaches (matrix : MatrixColumns banks) (restricted : RestrictionColumns banks)
    (minimum : MinimumColumns banks) (physical : PhysicalColumns banks)
    (projected : ProjectionColumns banks matrix) (programs : ProgramColumns banks) : Tables banks :=
  ⟨matrix, restricted, minimum, physical, projected, programs⟩

/-- The complete adopter returns the actual supplied nominal column structure. -/
theorem ofCaches_original (matrix : MatrixColumns banks) (restricted : RestrictionColumns banks)
    (minimum : MinimumColumns banks) (physical : PhysicalColumns banks)
    (projected : ProjectionColumns banks matrix) (programs : ProgramColumns banks) :
    ofCaches banks matrix restricted minimum physical projected programs =
      (⟨matrix, restricted, minimum, physical, projected, programs⟩ : Tables banks) := by rfl

/-- Read the actual retained outer matrix column. -/
def matrices (table : Tables banks) :
    DependentVector fun index : Fin count => VectorData (Matrix2 Rational) (parts.get index).count :=
  table.matrixColumn.val

/-- Read the actual retained outer affine-restriction column. -/
def restrictions (table : Tables banks) :
    DependentVector fun index : Fin count => VectorData (Matrix2 Rational) (parts.get index).count :=
  table.restrictionColumn.val

/-- Read the actual retained outer denominator-floor column. -/
def minima (table : Tables banks) :
    DependentVector fun index : Fin count => VectorData Rational (parts.get index).count :=
  table.minimumColumn.val

/-- Read the actual retained outer column of complete physical preparations. -/
def physicals (table : Tables banks) :
    DependentVector fun index : Fin count => DependentVector fun cell : Fin (parts.get index).count =>
      Prepared (sources index) (cellAt (parts.get index) cell).lower (cellAt (parts.get index) cell).upper :=
  table.physicalColumn.val

/-- Read the actual projected column beside its same retained matrix column. -/
def projections (table : Tables banks) :
    DependentVector fun index : Fin count => DependentVector fun cell : Fin (parts.get index).count =>
      Prepared (project (sources index) (((matrices banks table).get index) cell))
        (cellAt (parts.get index) cell).lower (cellAt (parts.get index) cell).upper :=
  table.projectionColumn.val

/-- Read the explicit original programme column without reducing a programme or table builder. -/
def programs (table : Tables banks) :
    DependentVector fun index : Fin count => VectorData RefinementProgram (parts.get index).count :=
  table.programColumn.val

/-- Each complete matrix row is the same original radial-bank table. -/
theorem matrices_original (table : Tables banks) (index : Fin count) :
    (matrices banks table).get index = CellPrograms.matrices (banks.get index) := table.matrixColumn.property index

/-- Each complete restriction row is the same original radial-bank table. -/
theorem restrictions_original (table : Tables banks) (index : Fin count) :
    (restrictions banks table).get index = CellPrograms.restrictions (banks.get index) :=
  table.restrictionColumn.property index

/-- Each complete floor row is the same original radial-bank table. -/
theorem minima_original (table : Tables banks) (index : Fin count) :
    (minima banks table).get index = CellPrograms.minima (banks.get index) := table.minimumColumn.property index

/-- Each complete physical-preparation row is the same original radial-bank table. -/
theorem physicals_original (table : Tables banks) (index : Fin count) :
    (physicals banks table).get index = CellPrograms.physicals (banks.get index) := table.physicalColumn.property index

/-- Each complete programme row is the same original admitted programme table. -/
theorem programs_original (table : Tables banks) (index : Fin count) :
    (programs banks table).get index = CellPrograms.programs (banks.get index) := table.programColumn.property index

/-- Each retained matrix entry is the original cached radial-cell matrix. -/
theorem matrix_original (table : Tables banks) (index : Fin count) (cell : Fin (parts.get index).count) :
    ((matrices banks table).get index) cell = CellPrograms.matrix (banks.get index) cell :=
  (congrArg (fun values : VectorData (Matrix2 Rational) (parts.get index).count => values cell)
    (matrices_original banks table index)).trans (CellPrograms.matrices_get (banks.get index) cell)

/-- Each complete projected row retains its original getter and the same supplied matrix entries. -/
theorem projections_original (table : Tables banks) (index : Fin count) :
    (projections banks table).get index = CellPrograms.projections (banks.get index)
      ((matrices banks table).get index) (matrix_original banks table index) := table.projectionColumn.property index

/-- The adopter retains all six actual outer column objects, including projected and programme owners. -/
theorem ofCaches_retained (matrix : MatrixColumns banks) (restricted : RestrictionColumns banks)
    (minimum : MinimumColumns banks) (physical : PhysicalColumns banks)
    (projected : ProjectionColumns banks matrix) (programs : ProgramColumns banks) :
    let table := ofCaches banks matrix restricted minimum physical projected programs
    matrices banks table = matrix.val ∧ restrictions banks table = restricted.val ∧
      minima banks table = minimum.val ∧ physicals banks table = physical.val ∧
        HEq (projections banks table) projected.val ∧ Tables.programs banks table = programs.val := by
  exact ⟨rfl, rfl, rfl, rfl, HEq.rfl, rfl⟩

/-- Adopt whole or individual original columns before constructing only genuinely absent getter views.

A supplied whole tuple returns before any callback. Otherwise each field
callback runs once outside entry producers; its Some branch returns the
actual supplied outer column. Only None materializes that original getter
column. Projected indices follow the selected actual matrix column, and
an existing programme column is retained independently of the other fields.
-/
def prepare (saved : Option (Tables banks))
    (matrixSaved : Unit → Option (MatrixColumns banks))
    (restrictedSaved : Unit → Option (RestrictionColumns banks))
    (minimumSaved : Unit → Option (MinimumColumns banks))
    (physicalSaved : Unit → Option (PhysicalColumns banks))
    (projectedSaved : (matrix : MatrixColumns banks) → Option (ProjectionColumns banks matrix))
    (programsSaved : Unit → Option (ProgramColumns banks)) : Tables banks :=
  match saved with
  | some retained => retained
  | none =>
    let matrix : MatrixColumns banks := match matrixSaved () with
      | some retained => retained
      | none => ⟨DependentVector.ofFn (fun index => CellPrograms.matrices (banks.get index)),
          fun index => DependentVector.ofFn_get _ index⟩
    let restricted : RestrictionColumns banks := match restrictedSaved () with
      | some retained => retained
      | none => ⟨DependentVector.ofFn (fun index => CellPrograms.restrictions (banks.get index)),
          fun index => DependentVector.ofFn_get _ index⟩
    let minimum : MinimumColumns banks := match minimumSaved () with
      | some retained => retained
      | none => ⟨DependentVector.ofFn (fun index => CellPrograms.minima (banks.get index)),
          fun index => DependentVector.ofFn_get _ index⟩
    let physical : PhysicalColumns banks := match physicalSaved () with
      | some retained => retained
      | none => ⟨DependentVector.ofFn (fun index => CellPrograms.physicals (banks.get index)),
          fun index => DependentVector.ofFn_get _ index⟩
    let projected : ProjectionColumns banks matrix := match projectedSaved matrix with
      | some retained => retained
      | none => ⟨DependentVector.ofFn (fun index => CellPrograms.projections (banks.get index)
          (matrix.val.get index) (fun cell =>
            (congrArg (fun table : VectorData (Matrix2 Rational) (parts.get index).count => table cell)
              (matrix.property index)).trans (CellPrograms.matrices_get (banks.get index) cell))),
          fun index => DependentVector.ofFn_get _ index⟩
    let programs : ProgramColumns banks := match programsSaved () with
      | some retained => retained
      | none => ⟨DependentVector.ofFn (fun index => CellPrograms.programs (banks.get index)),
          fun index => DependentVector.ofFn_get _ index⟩
    ofCaches banks matrix restricted minimum physical projected programs

/-- A complete supplied column cache survives before any field callback is evaluated. -/
theorem prepare_some (saved : Tables banks)
    (matrixSaved : Unit → Option (MatrixColumns banks))
    (restrictedSaved : Unit → Option (RestrictionColumns banks))
    (minimumSaved : Unit → Option (MinimumColumns banks))
    (physicalSaved : Unit → Option (PhysicalColumns banks))
    (projectedSaved : (matrix : MatrixColumns banks) → Option (ProjectionColumns banks matrix))
    (programsSaved : Unit → Option (ProgramColumns banks)) :
    prepare banks (some saved) matrixSaved restrictedSaved minimumSaved physicalSaved projectedSaved programsSaved =
      saved := by rfl

/-- The complete factory retains the whole-cache branch and every original field-selection order. -/
theorem prepare_original (saved : Option (Tables banks))
    (matrixSaved : Unit → Option (MatrixColumns banks))
    (restrictedSaved : Unit → Option (RestrictionColumns banks))
    (minimumSaved : Unit → Option (MinimumColumns banks))
    (physicalSaved : Unit → Option (PhysicalColumns banks))
    (projectedSaved : (matrix : MatrixColumns banks) → Option (ProjectionColumns banks matrix))
    (programsSaved : Unit → Option (ProgramColumns banks)) :
    prepare banks saved matrixSaved restrictedSaved minimumSaved physicalSaved projectedSaved programsSaved =
    match saved with
    | some retained => retained
    | none =>
      let matrix : MatrixColumns banks := match matrixSaved () with
        | some retained => retained
        | none => ⟨DependentVector.ofFn (fun index => CellPrograms.matrices (banks.get index)),
            fun index => DependentVector.ofFn_get _ index⟩
      let restricted : RestrictionColumns banks := match restrictedSaved () with
        | some retained => retained
        | none => ⟨DependentVector.ofFn (fun index => CellPrograms.restrictions (banks.get index)),
            fun index => DependentVector.ofFn_get _ index⟩
      let minimum : MinimumColumns banks := match minimumSaved () with
        | some retained => retained
        | none => ⟨DependentVector.ofFn (fun index => CellPrograms.minima (banks.get index)),
            fun index => DependentVector.ofFn_get _ index⟩
      let physical : PhysicalColumns banks := match physicalSaved () with
        | some retained => retained
        | none => ⟨DependentVector.ofFn (fun index => CellPrograms.physicals (banks.get index)),
            fun index => DependentVector.ofFn_get _ index⟩
      let projected : ProjectionColumns banks matrix := match projectedSaved matrix with
        | some retained => retained
        | none => ⟨DependentVector.ofFn (fun index => CellPrograms.projections (banks.get index)
            (matrix.val.get index) (fun cell =>
              (congrArg (fun table : VectorData (Matrix2 Rational) (parts.get index).count => table cell)
                (matrix.property index)).trans (CellPrograms.matrices_get (banks.get index) cell))),
            fun index => DependentVector.ofFn_get _ index⟩
      let programs : ProgramColumns banks := match programsSaved () with
        | some retained => retained
        | none => ⟨DependentVector.ofFn (fun index => CellPrograms.programs (banks.get index)),
            fun index => DependentVector.ofFn_get _ index⟩
      ofCaches banks matrix restricted minimum physical projected programs
    := by rfl

/-- A supplied programme column survives independently of all missing geometric columns. -/
theorem prepare_programs_saved
    (matrixSaved : Unit → Option (MatrixColumns banks))
    (restrictedSaved : Unit → Option (RestrictionColumns banks))
    (minimumSaved : Unit → Option (MinimumColumns banks))
    (physicalSaved : Unit → Option (PhysicalColumns banks))
    (projectedSaved : (matrix : MatrixColumns banks) → Option (ProjectionColumns banks matrix))
    (program : ProgramColumns banks) :
    programs banks (prepare banks none matrixSaved restrictedSaved minimumSaved physicalSaved projectedSaved
      (fun _ => some program)) = program.val := by rfl

/-- A supplied matrix column remains the actual index of every selected projected preparation. -/
theorem prepare_matrices_saved (matrix : MatrixColumns banks)
    (restrictedSaved : Unit → Option (RestrictionColumns banks))
    (minimumSaved : Unit → Option (MinimumColumns banks))
    (physicalSaved : Unit → Option (PhysicalColumns banks))
    (projectedSaved : (matrix : MatrixColumns banks) → Option (ProjectionColumns banks matrix))
    (programsSaved : Unit → Option (ProgramColumns banks)) :
    matrices banks (prepare banks none (fun _ => some matrix) restrictedSaved minimumSaved physicalSaved
      projectedSaved programsSaved) = matrix.val := by rfl

/-- Each retained matrix acts on the actual original radial quadrant and endpoint pair. -/
theorem matrices_parameter (table : Tables banks) (index : Fin count) (cell : Fin (parts.get index).count) :
    ((matrices banks table).get index) cell = parameterMatrix
      (quadrant (firsts index) (lasts index) (cellAt (parts.get index) cell)) (firsts index) (lasts index) :=
  (matrix_original banks table index cell).trans (CellPrograms.matrix_original (banks.get index) cell)

/-- Each retained restriction keeps its actual matrix and both original physical interval endpoints. -/
theorem restrictions_restrict (table : Tables banks) (index : Fin count) (cell : Fin (parts.get index).count) :
    ((restrictions banks table).get index) cell = Parameter.restrict ((matrices banks table).get index cell)
      (cellAt (parts.get index) cell).lower (cellAt (parts.get index) cell).upper :=
  (congrArg (fun values : VectorData (Matrix2 Rational) (parts.get index).count => values cell)
    (restrictions_original banks table index)).trans
      ((CellPrograms.restrictions_original (banks.get index) cell).trans
        (congrArg (fun matrix => Parameter.restrict matrix
          (cellAt (parts.get index) cell).lower (cellAt (parts.get index) cell).upper)
          (congrArg (fun values : VectorData (Matrix2 Rational) (parts.get index).count => values cell)
            (matrices_original banks table index)).symm))

/-- Each retained floor is the genuine original radial denominator floor on its bounded interval. -/
theorem minima_floor (table : Tables banks) (index : Fin count) (cell : Fin (parts.get index).count) :
    ((minima banks table).get index) cell = floor
      (quadrant (firsts index) (lasts index) (cellAt (parts.get index) cell))
      (firsts index) (lasts index) (cellAt (parts.get index) cell) :=
  (congrArg (fun values : VectorData Rational (parts.get index).count => values cell)
    (minima_original banks table index)).trans (CellPrograms.minima_original (banks.get index) cell)

/-- Every actual retained programme admits the same stored physical preparation's turning coefficient. -/
theorem programs_admitted (table : Tables banks) (index : Fin count) (cell : Fin (parts.get index).count) :
    (((programs banks table).get index) cell).Admits
      ((((physicals banks table).get index).get cell).turningCoefficient parameter) := by
  have programme := congrArg (fun values : VectorData RefinementProgram (parts.get index).count => values cell)
    (programs_original banks table index)
  have physical := congrArg (fun values => values.get cell) (physicals_original banks table index)
  rewrite [programme, physical]
  exact CellPrograms.programs_admitted (banks.get index) cell

end Tables

end TableViews

end CellPrograms

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial
