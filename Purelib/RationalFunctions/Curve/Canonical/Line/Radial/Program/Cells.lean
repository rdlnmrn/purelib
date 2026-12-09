module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Program.Comparison

import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Projection
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Integration.Program.Comparison
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.RationalFunctions.Curve.Canonical.Line.Program
import Purelib.Integration.Program.Gaussian.Rational
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.Polynomial.Ascending.Rational.Basic
import Purelib.Polynomial.Ascending.Rational.Reciprocal
import Purelib.Data.Rat.Geometric.Contraction
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Fraction.Order.Field

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Radial cell programs

Retain the original radial-cell preparations and programme banks, including their derived observations and geometry.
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

section CellSources

open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational

namespace CellPrograms

set_option genInjectivity false in
/-- Retained executable preparations, radial matrices, denominator floor and projected curve for `CellGeometry`. -/
structure CellGeometryData (source : RationalCurve) (cell : Interval) where
  /-- The same stored physical cell preparation without reconstructing its derivative bank. -/
  physical : Prepared source cell.lower cell.upper
  /-- The same actual radial parameter matrix stored beside its physical source cell. -/
  matrix : Matrix2 Rational
  /-- The stored affine restriction of the same original radial matrix. -/
  restricted : Matrix2 Rational
  /-- The same stored radial projection denominator floor. -/
  minimum : Rational
  /-- The projected rational curve for the same original source and radial matrix. -/
  projectedCurve : RationalCurve
  /-- The stored preparation of the projected curve on the same bounded cell. -/
  projected : Prepared projectedCurve cell.lower cell.upper

set_option genInjectivity false in
/-- Defining radial-matrix, floor and projection provenance equations for `CellGeometryData`. -/
structure CellGeometryLaws (source : RationalCurve) (first last : Canonical) (cell : Interval)
    (data : CellGeometryData source cell) : Prop where
  /-- The stored matrix retains its original quadrant, physical endpoints and bounded cell. -/
  matrix_eq : data.matrix = parameterMatrix (quadrant first last cell) first last
  /-- The stored restriction retains the same matrix and original physical cell endpoints. -/
  restricted_eq : data.restricted = Parameter.restrict data.matrix cell.lower cell.upper
  /-- The projection floor retains its original physical endpoints, quadrant and bounded cell. -/
  minimum_eq : data.minimum = floor (quadrant first last cell) first last cell
  /-- The projected curve retains the same source and stored radial matrix. -/
  projectedCurve_eq : data.projectedCurve = project source data.matrix

set_option genInjectivity false in
/-- Retained parameter-independent radial geometry, matrices, denominator floor and projected preparation of one cell.

These geometric caches depend only on the source curve, segment endpoints and
bounded interval, so weighted source programs can reuse them without replay.
-/
structure CellGeometry (source : RationalCurve) (first last : Canonical) (cell : Interval) where
  /-- The retained executable preparations, radial matrices, denominator floor and projected curve. -/
  data : CellGeometryData source cell
  /-- The defining radial-matrix, floor and projection provenance laws. -/
  laws : CellGeometryLaws source first last cell data

namespace CellGeometry

variable {source : RationalCurve} {first last : Canonical} {cell : Interval}
  (geometry : CellGeometry source first last cell)

/-- Read the stored physical cell preparation without reconstructing its derivative bank. -/
abbrev physical : Prepared source cell.lower cell.upper := geometry.data.physical

/-- Read the stored radial parameter matrix beside its physical source cell. -/
abbrev matrix : Matrix2 Rational := geometry.data.matrix

/-- The stored matrix retains its original quadrant, physical endpoints and bounded cell. -/
theorem matrix_original : geometry.matrix = parameterMatrix (quadrant first last cell) first last :=
  geometry.laws.matrix_eq

/-- Read the stored affine restriction of the same original radial matrix. -/
abbrev restricted : Matrix2 Rational := geometry.data.restricted

/-- The stored restriction retains the same matrix and original physical cell endpoints. -/
theorem restricted_original : geometry.restricted = Parameter.restrict geometry.matrix cell.lower cell.upper :=
  geometry.laws.restricted_eq

/-- Read the stored radial projection denominator floor. -/
abbrev minimum : Rational := geometry.data.minimum

/-- The projection floor retains its original physical endpoints, quadrant and bounded cell. -/
theorem minimum_original : geometry.minimum = floor (quadrant first last cell) first last cell :=
  geometry.laws.minimum_eq

/-- Read the projected rational curve for the same original source and radial matrix. -/
abbrev projectedCurve : RationalCurve := geometry.data.projectedCurve

/-- The projected curve retains the same source and stored radial matrix. -/
theorem projectedCurve_original : geometry.projectedCurve = project source geometry.matrix :=
  geometry.laws.projectedCurve_eq

/-- Read the stored preparation of the projected curve on the same bounded cell. -/
abbrev projected : Prepared geometry.projectedCurve cell.lower cell.upper := geometry.data.projected

end CellGeometry

set_option genInjectivity false in
/-- Retained original preparations, projection caches, programme and output head of one bounded radial cell.

The nominal structure keeps the retained radial cell geometry together with
its rational expression caches, admitted source program and output head. No
source/period or scanner comparison is a field.
-/
structure Entry (source : RationalCurve) (first last : Canonical) (parameter : Rational)
    (cell : Interval) where
  /-- The retained parameter-independent physical/projected preparations, matrices and denominator floor. -/
  geometry : CellGeometry source first last cell
  /-- The retained rational turning expression for this bounded cell. -/
  expression : RationalPolynomial
  /-- The retained reciprocal-scaled numerator polynomial. -/
  scaled : CoefficientPolynomial
  /-- The retained reciprocal residual polynomial. -/
  residual : CoefficientPolynomial
  /-- The same original source program of the supplied bounded cell. -/
  program : RefinementProgram
  /-- The stored program genuinely admits its retained physical preparation's coefficient. -/
  admitted : program.Admits (geometry.physical.turningCoefficient parameter)
  /-- The actual completed program output head without invoking its output factory. -/
  head : CoherentNamed
  /-- The retained head belongs to that exact stored original source program. -/
  head_original : head = program.output

namespace Entry

variable {source : RationalCurve} {first last : Canonical} {parameter : Rational} {cell : Interval}
  (entry : Entry source first last parameter cell)

/-- Read the stored physical cell preparation without reconstructing its derivative bank. -/
abbrev physical : Prepared source cell.lower cell.upper := entry.geometry.physical

/-- Read the stored radial parameter matrix beside its physical source cell. -/
abbrev matrix : Matrix2 Rational := entry.geometry.matrix

/-- The stored matrix retains its original quadrant, physical endpoints and bounded cell. -/
theorem matrix_original : entry.matrix = parameterMatrix (quadrant first last cell) first last :=
  entry.geometry.matrix_original

/-- Read the stored affine restriction of the same original radial matrix. -/
abbrev restricted : Matrix2 Rational := entry.geometry.restricted

/-- The stored restriction retains the same matrix and original physical cell endpoints. -/
theorem restricted_original : entry.restricted = Parameter.restrict entry.matrix cell.lower cell.upper :=
  entry.geometry.restricted_original

/-- Read the stored radial projection denominator floor. -/
abbrev minimum : Rational := entry.geometry.minimum

/-- The projection floor retains its original physical endpoints, quadrant and bounded cell. -/
theorem minimum_original : entry.minimum = floor (quadrant first last cell) first last cell :=
  entry.geometry.minimum_original

/-- Read the projected rational curve for the same original source and radial matrix. -/
abbrev projectedCurve : RationalCurve := entry.geometry.projectedCurve

/-- The projected curve retains the same source and stored radial matrix. -/
theorem projectedCurve_original : entry.projectedCurve = project source entry.matrix :=
  entry.geometry.projectedCurve_original

/-- Read the stored preparation of the projected curve on the same bounded cell. -/
abbrev projected : Prepared entry.projectedCurve cell.lower cell.upper := entry.geometry.projected

end Entry

end CellPrograms

/-- Actual radial-cell programs retain their source, preparations, bounded partition and completed output heads.

Each entry is a nominal structure storing the original matrices, denominator
floors, projected curves/preparations and rational expression caches beside
each admitted source program. It preserves cell order and nominal source
indices; no source/period or scanner comparison is a field.
-/
abbrev CellPrograms (source : RationalCurve) (first last : Canonical) (parameter : Rational)
    (actual : AxisPartition 0 1 (cuts first last)) :=
  DependentVector fun entry : Fin actual.count =>
    CellPrograms.Entry source first last parameter (cellAt actual entry)

namespace CellPrograms

section Construction

variable (source : RationalCurve) (first last : Canonical)
  (source_original : source = Line.segment first last) (parameter : Rational)
  (actual : AxisPartition 0 1 (cuts first last))
  (curve : {value : RationalCurve // value = source}) (whole : Prepared source 0 1)
  (lower upper reciprocal : Rational) (block : Nat) (positive : 0 < lower)
  (normBounds : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
    lower ≤ (whole.position parameter time).norm ∧ (whole.position parameter time).norm ≤ upper)
  (reciprocal_original : reciprocal = upper⁻¹)
  (block_original : block = Purelib.Data.Rat.Geometric.Contraction.block lower upper)

/-- Construct the original radial-cell source bank from true whole-segment bounds and supplied shared scalar caches.

The supplied source is the actual endpoint segment. Every cell restricts
its same whole preparation, constructs its radial/projection data once,
and adopts its new expression, scaled numerator and residual into the
original rational program constructor. Whole-cell bounds and the true
quotient tangent derive each admission internally. The reciprocal and
block are retained outside the entry factory.
-/
def ofBounds : CellPrograms source first last parameter actual :=
  DependentVector.ofFn fun entry =>
    let cell := cellAt actual entry
    let physical := whole.restrict cell.lower cell.upper
    let matrix := parameterMatrix (quadrant first last cell) first last
    let restricted := Parameter.restrict matrix cell.lower cell.upper
    let minimum := floor (quadrant first last cell) first last cell
    let projectedCurve := project curve.val matrix
    have projected_original : projectedCurve = project source matrix :=
      congrArg (fun original => project original matrix) curve.property
    let projected := Prepared.ofCurve projectedCurve cell.lower cell.upper
    let expression := Line.turningExpression first last parameter cell.lower cell.upper
    let numeratorBound := ((cell.upper - cell.lower) * (first.re * last.im - first.im * last.re)) ^ 2
    have uniform (time : Rational) (initial : 0 ≤ time) (terminal : time ≤ 1) :
        lower ≤ (physical.position parameter (cell.lower + (cell.upper - cell.lower) * time)).norm ∧
          (physical.position parameter (cell.lower + (cell.upper - cell.lower) * time)).norm ≤ upper := by
      have bounds := actual.interval_bounds (cellAt_mem actual entry)
      have inside := restricted_inside (cell := cell) time ⟨initial, terminal⟩
      exact normBounds _ (bounds.1.trans inside.1) (inside.2.trans bounds.2)
    have bounds : RefinementProgram.RationalBounds expression lower upper numeratorBound :=
      Line.turningExpression_bounds source first last source_original physical parameter expression rfl
        lower upper positive uniform
    let scaled := Basic.scale reciprocal expression.numerator
    let residual := Reciprocal.residual expression.denominator reciprocal
    let program := RefinementProgram.ofRationalCaches expression lower upper numeratorBound reciprocal
      bounds reciprocal_original scaled residual rfl rfl block block_original
    have admitted : program.Admits (physical.turningCoefficient parameter) := by
      apply (RefinementProgram.ofRationalCaches_admits expression lower upper numeratorBound reciprocal
        bounds reciprocal_original scaled residual rfl rfl block block_original).congr
      intro time initial terminal
      exact Line.turningExpression_coefficient source first last source_original physical parameter expression rfl time
        (positive.trans_le (uniform time initial terminal).1).ne'
    let output := program.output
    ⟨⟨⟨physical, matrix, restricted, minimum, projectedCurve, projected⟩,
        ⟨rfl, rfl, rfl, projected_original⟩⟩,
      expression, scaled, residual, program, admitted, output, rfl⟩

/-- The bound-derived cell bank keeps the complete original restricted whole preparation in its physical field. -/
theorem ofBounds_physical (entry : Fin actual.count) :
    ((ofBounds source first last source_original parameter actual curve whole lower upper reciprocal block
      positive normBounds reciprocal_original block_original).get entry).physical =
      whole.restrict (cellAt actual entry).lower (cellAt actual entry).upper := by
  dsimp only [ofBounds]
  rewrite [DependentVector.ofFn_get]
  rfl

end Construction

variable {source : RationalCurve} {first last : Canonical} {parameter : Rational}
variable {actual : AxisPartition 0 1 (cuts first last)} (cells : CellPrograms source first last parameter actual)

/-- Read the same stored physical cell preparation without reconstructing its derivative bank. -/
def physical (entry : Fin actual.count) :
    Prepared source (cellAt actual entry).lower (cellAt actual entry).upper := (cells.get entry).physical

/-- Read the same original source program of the supplied bounded cell. -/
def program (entry : Fin actual.count) : RefinementProgram := (cells.get entry).program

/-- The stored program genuinely admits its retained physical preparation's coefficient. -/
theorem admitted (entry : Fin actual.count) :
    (program cells entry).Admits ((physical cells entry).turningCoefficient parameter) :=
  (cells.get entry).admitted

/-- Read the actual completed program output head without invoking its output factory. -/
def head (entry : Fin actual.count) : CoherentNamed := (cells.get entry).head

/-- The retained head belongs to that exact stored original source program. -/
theorem head_original (entry : Fin actual.count) : head cells entry = (program cells entry).output :=
  (cells.get entry).head_original

/-- Read the same actual radial parameter matrix stored beside its physical source cell. -/
def matrix (entry : Fin actual.count) : Matrix2 Rational := (cells.get entry).matrix

/-- The stored matrix retains its original quadrant, physical endpoints and bounded cell. -/
theorem matrix_original (entry : Fin actual.count) : matrix cells entry =
    parameterMatrix (quadrant first last (cellAt actual entry)) first last := (cells.get entry).matrix_original

/-- Read the stored affine restriction of the same original radial matrix. -/
def restricted (entry : Fin actual.count) : Matrix2 Rational := (cells.get entry).restricted

/-- The stored restriction retains the same matrix and original physical cell endpoints. -/
theorem restricted_original (entry : Fin actual.count) : restricted cells entry =
    Parameter.restrict (matrix cells entry) (cellAt actual entry).lower (cellAt actual entry).upper :=
  (cells.get entry).restricted_original

/-- Read the same stored radial projection denominator floor. -/
def minimum (entry : Fin actual.count) : Rational := (cells.get entry).minimum

/-- The projection floor retains its original physical endpoints, quadrant and bounded cell. -/
theorem minimum_original (entry : Fin actual.count) : minimum cells entry =
    floor (quadrant first last (cellAt actual entry)) first last (cellAt actual entry) :=
  (cells.get entry).minimum_original

/-- Adopt the complete stored projected preparation under its same original source and matrix equation. -/
def projected (entry : Fin actual.count) :
    Prepared (project source (matrix cells entry)) (cellAt actual entry).lower (cellAt actual entry).upper :=
  (cells.get entry).projected.cast (cells.get entry).projectedCurve_original

/-- The projected view retains the entire same stored preparation and its derivative/edge caches. -/
theorem projected_original (entry : Fin actual.count) :
    HEq (projected cells entry) (cells.get entry).projected :=
  (cells.get entry).projected.cast_original (cells.get entry).projectedCurve_original

open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

/-- Materialize the same retained radial matrices once in their original bounded cell order. -/
def matrices : VectorData (Matrix2 Rational) actual.count := vectorOfFn fun entry => matrix cells entry

/-- Every materialized matrix entry is the original stored cell matrix. -/
theorem matrices_get (entry : Fin actual.count) : matrices cells entry = matrix cells entry :=
  vectorOfFn_apply _ entry

/-- Materialize the same retained restricted matrices without repeating their affine restriction. -/
def restrictions : VectorData (Matrix2 Rational) actual.count := vectorOfFn fun entry => restricted cells entry

/-- Every materialized restriction entry is the original stored restricted matrix. -/
theorem restrictions_get (entry : Fin actual.count) : restrictions cells entry = restricted cells entry :=
  vectorOfFn_apply _ entry

/-- Materialize the same retained denominator floors without repeating their geometric computation. -/
def minima : VectorData Rational actual.count := vectorOfFn fun entry => minimum cells entry

/-- Every materialized floor entry is the original stored radial floor. -/
theorem minima_get (entry : Fin actual.count) : minima cells entry = minimum cells entry := vectorOfFn_apply _ entry

/-- Materialize the same original physical preparation pointers beside their exact retained cell intervals. -/
def physicals : DependentVector fun entry : Fin actual.count =>
    Prepared source (cellAt actual entry).lower (cellAt actual entry).upper :=
  DependentVector.ofFn fun entry => physical cells entry

/-- Every materialized physical entry is the complete original stored preparation. -/
theorem physicals_get (entry : Fin actual.count) : (physicals cells).get entry = physical cells entry :=
  DependentVector.ofFn_get _ entry

/-- Materialize the same projected preparation pointers beside a supplied exact matrix table.

The original projected curve identity and supplied matrix readback only
transport its curve index. The derivative, cleared edge and all original
preparation caches remain supplied; no projection or preparation is rebuilt.
-/
def projections (supplied : VectorData (Matrix2 Rational) actual.count)
    (retained : ∀ entry, supplied entry = matrix cells entry) :
    DependentVector fun entry : Fin actual.count =>
      Prepared (project source (supplied entry)) (cellAt actual entry).lower (cellAt actual entry).upper :=
  DependentVector.ofFn fun entry => (projected cells entry).cast
    (congrArg (project source) (retained entry).symm)

/-- Every projected table entry retains its complete original preparation through its exact curve equation. -/
theorem projections_get (supplied : VectorData (Matrix2 Rational) actual.count)
    (retained : ∀ entry, supplied entry = matrix cells entry) (entry : Fin actual.count) :
    (projections cells supplied retained).get entry =
      (projected cells entry).cast (congrArg (project source) (retained entry).symm) :=
  DependentVector.ofFn_get _ entry

/-- Materialize the same genuinely admitted original program pointers without replaying a source factory. -/
def programs : VectorData RefinementProgram actual.count := vectorOfFn fun entry => program cells entry

/-- Every materialized program entry is the same stored original source program. -/
theorem programs_get (entry : Fin actual.count) : programs cells entry = program cells entry :=
  vectorOfFn_apply _ entry

/-- The materialized original programs genuinely admit the same retained physical preparation coefficients. -/
theorem programs_admitted (entry : Fin actual.count) :
    (programs cells entry).Admits (((physicals cells).get entry).turningCoefficient parameter) := by
  rewrite [programs_get, physicals_get]
  exact admitted cells entry

/-- Materialize the same completed original output heads without invoking their program-output factories. -/
def heads : VectorData CoherentNamed actual.count := vectorOfFn fun entry => head cells entry

/-- Every materialized head entry is the same stored completed original output. -/
theorem heads_get (entry : Fin actual.count) : heads cells entry = head cells entry := vectorOfFn_apply _ entry

/-- The materialized completed heads belong to their same materialized original program pointers. -/
theorem heads_original (entry : Fin actual.count) : heads cells entry = (programs cells entry).output :=
  (heads_get cells entry).trans ((head_original cells entry).trans
    (congrArg RefinementProgram.output (programs_get cells entry).symm))

/-- The materialized original matrices retain their genuine radial quadrant and physical endpoint equation. -/
theorem matrices_original (entry : Fin actual.count) : matrices cells entry =
    parameterMatrix (quadrant first last (cellAt actual entry)) first last :=
  (matrices_get cells entry).trans (matrix_original cells entry)

/-- The materialized original restrictions retain the same matrix and physical interval endpoints. -/
theorem restrictions_original (entry : Fin actual.count) : restrictions cells entry =
    Parameter.restrict (matrices cells entry) (cellAt actual entry).lower (cellAt actual entry).upper :=
  (restrictions_get cells entry).trans ((restricted_original cells entry).trans
    (congrArg (fun matrix => Parameter.restrict matrix (cellAt actual entry).lower (cellAt actual entry).upper)
      (matrices_get cells entry).symm))

/-- The materialized original minima retain their genuine radial quadrant, physical endpoints and bounded interval. -/
theorem minima_original (entry : Fin actual.count) : minima cells entry =
    floor (quadrant first last (cellAt actual entry)) first last (cellAt actual entry) :=
  (minima_get cells entry).trans (minimum_original cells entry)

end CellPrograms

end CellSources

section RestrictedObservations

variable (start finish : Canonical) (actual : AxisPartition 0 1 (cuts start finish))
variable {cell : Interval} (member : cell ∈ actual.intervals)
variable (source canonical : RationalCurve) (matrix restricted : Matrix2 Rational) (minimum : Rational)
variable (source_eq : source = segment start finish)
variable (matrix_eq : matrix = parameterMatrix (quadrant start finish cell) start finish)
variable (restricted_eq : restricted = Parameter.restrict matrix cell.lower cell.upper)
variable (minimum_eq : minimum = floor (quadrant start finish cell) start finish cell)
variable (canonical_eq : canonical = diamondSide (quadrant start finish cell))
variable (whole : RationalCurve.Turning.Prepared source 0 1)
variable (original : RationalCurve.Turning.Prepared source cell.lower cell.upper)
variable (target : RationalCurve.Turning.Prepared (project source matrix) cell.lower cell.upper)
variable (canonicalWhole : RationalCurve.Turning.Prepared canonical 0 1)
variable (canonicalPart : RationalCurve.Turning.Prepared canonical
  (Parameter.value matrix cell.lower) (Parameter.value matrix cell.upper))
variable (parameter : Rational) (positive : 0 < parameter)
variable (comparison : Path.Winding.Comparison whole.edge parameter)

variable (canonicalProgram intervalProgram sourceProgram : RefinementProgram)
variable (canonicalAdmitted : canonicalProgram.Admits (canonicalWhole.turningCoefficient parameter))
variable (intervalAdmitted : intervalProgram.Admits (canonicalPart.turningCoefficient parameter))
variable (sourceAdmitted : sourceProgram.Admits (original.turningCoefficient parameter))
variable (intervalObservation : intervalProgram.Observation) (sourceObservation : sourceProgram.Observation)

/-- The exact radial comparison payment is nonnegative for a positive floor and nonnegative programme scales. -/
private theorem restricted_payment_nonnegative
    (determinant minimum span canonicalScale intervalScale sourceScale : Rational)
    (minimumPositive : 0 < minimum) (canonicalNonnegative : 0 ≤ canonicalScale)
    (intervalNonnegative : 0 ≤ intervalScale) (sourceNonnegative : 0 ≤ sourceScale) :
    0 ≤ 8 * ((determinant ^ 2 / minimum ^ 4 + span ^ 2) * canonicalScale + intervalScale + sourceScale) := by
  have eightNonnegative : (0 : Rational) ≤ 8 := by decide
  have zeroSum : (0 : Rational) ≤ 0 + 0 := by decide
  have sumNonnegative (left right : Rational) (leftNonnegative : 0 ≤ left) (rightNonnegative : 0 ≤ right) :
      0 ≤ left + right := zeroSum.trans
    (Arithmetic.add_le_add_direct (first := 0) (second := left) (third := 0) (fourth := right)
      leftNonnegative rightNonnegative)
  have determinantNonnegative : 0 ≤ determinant ^ 2 := Arithmetic.sq_nonneg_direct determinant
  have floorNonnegative : 0 ≤ minimum ^ 4 := (Arithmetic.pow_pos_direct (source := minimum) minimumPositive 4).le
  let tangentScale : Rational := determinant ^ 2 / minimum ^ 4
  have tangentNonnegative : 0 ≤ tangentScale :=
    Field.div_nonneg_direct (numerator := determinant ^ 2) (denominator := minimum ^ 4)
      determinantNonnegative floorNonnegative
  let coefficient : Rational := tangentScale + span ^ 2
  have coefficientNonnegative : 0 ≤ coefficient :=
    sumNonnegative tangentScale (span ^ 2) tangentNonnegative (Arithmetic.sq_nonneg_direct span)
  let weighted : Rational := coefficient * canonicalScale
  have weightedNonnegative : 0 ≤ weighted :=
    Arithmetic.mul_nonneg_direct (left := coefficient) (right := canonicalScale)
      coefficientNonnegative canonicalNonnegative
  let withInterval : Rational := weighted + intervalScale
  have withIntervalNonnegative : 0 ≤ withInterval :=
    sumNonnegative weighted intervalScale weightedNonnegative intervalNonnegative
  let total : Rational := withInterval + sourceScale
  have totalNonnegative : 0 ≤ total := sumNonnegative withInterval sourceScale withIntervalNonnegative sourceNonnegative
  exact Arithmetic.mul_nonneg_direct (left := 8) (right := total) eightNonnegative totalNonnegative

/-- Compare the same signed radial interval and physical cell through their retained observations.

The original whole scan, actual radial matrix and positive denominator
floor derive the signed coefficient and finite sample payment. Both
supplied observations keep their own heads, geometric streams and complete
controllers; no programme or observer is reconstructed.
-/
def restricted_output_equivalent_ofObservations :
    Purelib.Approximation.Gaussian.Equivalence.NamedEquivalent
      intervalObservation.output.name sourceObservation.output.name := by
  have bounds := restricted_bounds start finish actual member source matrix restricted minimum source_eq
    matrix_eq restricted_eq minimum_eq whole parameter comparison
  let scale : Rational := 8 * ((restricted.determinant ^ 2 / minimum ^ 4 +
    (Parameter.value matrix cell.upper - Parameter.value matrix cell.lower) ^ 2) *
      canonicalProgram.errorScale + intervalProgram.errorScale + sourceProgram.errorScale)
  have nonnegative : 0 ≤ scale :=
    restricted_payment_nonnegative restricted.determinant minimum
      (Parameter.value matrix cell.upper - Parameter.value matrix cell.lower)
      canonicalProgram.errorScale intervalProgram.errorScale sourceProgram.errorScale bounds.1
      canonicalProgram.errorScale_nonneg intervalProgram.errorScale_nonneg sourceProgram.errorScale_nonneg
  have samples (stage : Nat) : Gaussian.Norm.Basic.normSq
      (intervalObservation.geometric.sample stage - sourceObservation.geometric.sample stage) ≤
      quarterRadius scale stage := by
    rewrite [intervalObservation.geometric_original, sourceObservation.geometric_original]
    exact restricted_sample_le start finish actual member source canonical matrix restricted minimum source_eq
      matrix_eq restricted_eq minimum_eq canonical_eq whole original target canonicalWhole canonicalPart
      parameter positive comparison canonicalProgram intervalProgram sourceProgram
      canonicalAdmitted intervalAdmitted sourceAdmitted stage
  let compared := Purelib.Integration.Program.Comparison.geometricNamed_equivalent_of_samples_close
    intervalObservation.geometric sourceObservation.geometric scale nonnegative samples
  exact intervalObservation.comparison.trans (compared.trans sourceObservation.comparison.symm)

/-- The observed radial comparison retains the complete supplied-controller composition.

Any proofs of the same derived payment and sample estimate preserve this
whole value. The interval and physical controller pointers remain its
outer factors in the original comparison direction.
-/
theorem restricted_output_equivalent_ofObservations_original
    (nonnegative : 0 ≤ 8 * ((restricted.determinant ^ 2 / minimum ^ 4 +
      (Parameter.value matrix cell.upper - Parameter.value matrix cell.lower) ^ 2) *
        canonicalProgram.errorScale + intervalProgram.errorScale + sourceProgram.errorScale))
    (samples : ∀ stage, Gaussian.Norm.Basic.normSq
      (intervalObservation.geometric.sample stage - sourceObservation.geometric.sample stage) ≤
      quarterRadius
        (8 * ((restricted.determinant ^ 2 / minimum ^ 4 +
          (Parameter.value matrix cell.upper - Parameter.value matrix cell.lower) ^ 2) *
            canonicalProgram.errorScale + intervalProgram.errorScale + sourceProgram.errorScale)) stage) :
    restricted_output_equivalent_ofObservations start finish actual member source canonical matrix restricted minimum
      source_eq matrix_eq restricted_eq minimum_eq canonical_eq whole original target canonicalWhole canonicalPart
      parameter positive comparison canonicalProgram intervalProgram sourceProgram canonicalAdmitted intervalAdmitted
      sourceAdmitted intervalObservation sourceObservation =
        intervalObservation.comparison.trans
          ((Purelib.Integration.Program.Comparison.geometricNamed_equivalent_of_samples_close
            intervalObservation.geometric sourceObservation.geometric
            (8 * ((restricted.determinant ^ 2 / minimum ^ 4 +
              (Parameter.value matrix cell.upper - Parameter.value matrix cell.lower) ^ 2) *
                canonicalProgram.errorScale + intervalProgram.errorScale + sourceProgram.errorScale))
            nonnegative samples).trans sourceObservation.comparison.symm) := by
  rfl

end RestrictedObservations

namespace CellPrograms

open Purelib.Polynomial.Ascending.Rational

section Geometry

variable {source : RationalCurve} {first last : Canonical} {oldParameter : Rational}
variable {actual : AxisPartition 0 1 (cuts first last)} (original : CellPrograms source first last oldParameter actual)
variable (sourceOriginal : source = Line.segment first last) (parameter lower upper reciprocal : Rational)
variable (block : Nat) (positive : 0 < lower)
variable (normBounds : ∀ entry time, 0 ≤ time → time ≤ 1 →
  lower ≤ ((physical original entry).position parameter
    ((cellAt actual entry).lower + ((cellAt actual entry).upper - (cellAt actual entry).lower) * time)).norm ∧
  ((physical original entry).position parameter
    ((cellAt actual entry).lower +
          ((cellAt actual entry).upper - (cellAt actual entry).lower) * time)).norm ≤ upper)
variable (reciprocalOriginal : reciprocal = upper⁻¹)
variable (blockOriginal : block = Purelib.Data.Rat.Geometric.Contraction.block lower upper)

open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)

/-- Construct the weighted programme and output fields while keeping the same retained radial cell geometry.

The supplied original physical preparation and scalar caches determine the
expression, scaled numerator, residual, admitted programme and output.
-/
private def ofGeometryEntry (entry : Fin actual.count)
    (retained : Entry source first last oldParameter (cellAt actual entry))
    (sourceOriginal : source = Line.segment first last) (parameter lower upper reciprocal : Rational)
    (block : Nat) (positive : 0 < lower)
    (normBounds : ∀ time, 0 ≤ time → time ≤ 1 →
      lower ≤ (retained.physical.position parameter
        ((cellAt actual entry).lower + ((cellAt actual entry).upper - (cellAt actual entry).lower) * time)).norm ∧
      (retained.physical.position parameter
        ((cellAt actual entry).lower +
          ((cellAt actual entry).upper - (cellAt actual entry).lower) * time)).norm ≤ upper)
    (reciprocalOriginal : reciprocal = upper⁻¹)
    (blockOriginal : block = Purelib.Data.Rat.Geometric.Contraction.block lower upper) :
    Entry source first last parameter (cellAt actual entry) :=
  let cell := cellAt actual entry
  let cellPhysical := retained.physical
  let expression := Line.turningExpression first last parameter cell.lower cell.upper
  let numeratorBound := ((cell.upper - cell.lower) * (first.re * last.im - first.im * last.re)) ^ 2
  have bounds : RefinementProgram.RationalBounds expression lower upper numeratorBound :=
    Line.turningExpression_bounds source first last sourceOriginal cellPhysical parameter expression rfl
      lower upper positive normBounds
  let scaled := Basic.scale reciprocal expression.numerator
  let residual := Reciprocal.residual expression.denominator reciprocal
  let program := RefinementProgram.ofRationalCaches expression lower upper numeratorBound reciprocal
    bounds reciprocalOriginal scaled residual rfl rfl block blockOriginal
  have admitted : program.Admits (cellPhysical.turningCoefficient parameter) := by
    apply (RefinementProgram.ofRationalCaches_admits expression lower upper numeratorBound reciprocal
      bounds reciprocalOriginal scaled residual rfl rfl block blockOriginal).congr
    intro time initial terminal
    exact Line.turningExpression_coefficient source first last sourceOriginal cellPhysical
      parameter expression rfl time (positive.trans_le (normBounds time initial terminal).1).ne'
  let output := program.output
  ⟨retained.geometry, expression, scaled, residual, program, admitted, output, rfl⟩

/-- Retain each original radial geometry entry while constructing its missing weighted source programme.

The original physical and projected preparations, radial matrix, affine
restriction and denominator floor remain supplied values. Genuine norm
bounds derive the new coefficient admission; only the new expression,
scaled numerator, residual, programme and output head are computed.
-/
def ofGeometry (original : CellPrograms source first last oldParameter actual)
    (sourceOriginal : source = Line.segment first last) (parameter lower upper reciprocal : Rational)
    (block : Nat) (positive : 0 < lower)
    (normBounds : ∀ entry time, 0 ≤ time → time ≤ 1 →
      lower ≤ ((physical original entry).position parameter
        ((cellAt actual entry).lower + ((cellAt actual entry).upper - (cellAt actual entry).lower) * time)).norm ∧
      ((physical original entry).position parameter
        ((cellAt actual entry).lower +
          ((cellAt actual entry).upper - (cellAt actual entry).lower) * time)).norm ≤ upper)
    (reciprocalOriginal : reciprocal = upper⁻¹)
    (blockOriginal : block = Purelib.Data.Rat.Geometric.Contraction.block lower upper) :
    CellPrograms source first last parameter actual :=
  DependentVector.ofFn fun entry =>
    ofGeometryEntry entry (original.get entry) sourceOriginal parameter lower upper reciprocal block positive
      (normBounds entry) reciprocalOriginal blockOriginal

/-- Weighted source adoption preserves all six complete original geometric fields. -/
theorem ofGeometry_original (entry : Fin actual.count) :
    let adopted := (ofGeometry original sourceOriginal parameter lower upper reciprocal block positive
      normBounds reciprocalOriginal blockOriginal).get entry
    let retained := original.get entry
    adopted.physical = retained.physical ∧ adopted.matrix = retained.matrix ∧
      adopted.restricted = retained.restricted ∧ adopted.minimum = retained.minimum ∧
      adopted.projectedCurve = retained.projectedCurve ∧ HEq adopted.projected retained.projected := by
  dsimp only [ofGeometry]
  rewrite [DependentVector.ofFn_get]
  exact ⟨rfl, rfl, rfl, rfl, rfl, HEq.rfl⟩

/-- The new weighted cell retains the same complete original physical preparation. -/
theorem ofGeometry_physical (entry : Fin actual.count) :
    physical (ofGeometry original sourceOriginal parameter lower upper reciprocal block positive
      normBounds reciprocalOriginal blockOriginal) entry = physical original entry :=
  (ofGeometry_original original sourceOriginal parameter lower upper reciprocal block positive
    normBounds reciprocalOriginal blockOriginal entry).1

/-- The new weighted bank reads the same original radial matrix. -/
theorem ofGeometry_matrix (entry : Fin actual.count) :
    matrix (ofGeometry original sourceOriginal parameter lower upper reciprocal block positive
      normBounds reciprocalOriginal blockOriginal) entry = matrix original entry := by
  dsimp only [matrix, ofGeometry]
  rewrite [DependentVector.ofFn_get]
  rfl

/-- The new weighted bank reads the same original affine restriction. -/
theorem ofGeometry_restricted (entry : Fin actual.count) :
    restricted (ofGeometry original sourceOriginal parameter lower upper reciprocal block positive
      normBounds reciprocalOriginal blockOriginal) entry = restricted original entry := by
  dsimp only [restricted, ofGeometry]
  rewrite [DependentVector.ofFn_get]
  rfl

/-- The new weighted bank reads the same original denominator floor. -/
theorem ofGeometry_minimum (entry : Fin actual.count) :
    minimum (ofGeometry original sourceOriginal parameter lower upper reciprocal block positive
      normBounds reciprocalOriginal blockOriginal) entry = minimum original entry := by
  dsimp only [minimum, ofGeometry]
  rewrite [DependentVector.ofFn_get]
  rfl

/-- The new weighted bank retains the complete original projected preparation. -/
theorem ofGeometry_projected (entry : Fin actual.count) :
    HEq (projected (ofGeometry original sourceOriginal parameter lower upper reciprocal block positive
      normBounds reciprocalOriginal blockOriginal) entry) (projected original entry) :=
  (projected_original _ entry).trans
    ((ofGeometry_original original sourceOriginal parameter lower upper reciprocal block positive
      normBounds reciprocalOriginal blockOriginal entry).2.2.2.2.2.trans (projected_original original entry).symm)

end Geometry

end CellPrograms

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial
