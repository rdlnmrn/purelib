module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Projection
public import Purelib.Geometry.Projective.Homography.Parameter.Normalization
public import Purelib.Integration.Program.Gaussian.Admission.Reparameterization
public import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Basic
public import Purelib.Data.Vector.Dependent
import Purelib.Integration.Program.Comparison
import Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Geometric.Contraction
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Original radial-cell coefficients and admitted programs

Actual affine restriction retains the same original radial matrix and
its denominator floor, including descending and constant side parameters.
A supplied independent whole-path scan proves zero exclusion. Genuine
quotient tangents and three actual admissions compare each physical cell
with its signed canonical interval through the original finite primitive.

The positive-orientation normalization operations remain unchanged. Their
same original Prepared banks and supplied normalized matrices pay the
original two-program sample and output comparisons.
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
open Purelib.Geometry.Rational.Box (coordinate_between)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)

/-- The same original cell floor bounds the supplied actual normalized matrix throughout the whole unit cell. -/
theorem normalized_floor_le (start finish : Canonical) (index : Quadrant) (cell : Interval)
    (matrix normalized : Matrix2 Rational) (matrix_eq : matrix = parameterMatrix index start finish)
    (normalized_eq : normalized = Parameter.normalize matrix cell.lower cell.upper)
    (minimum : Rational) (minimum_eq : minimum = floor index start finish cell)
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    minimum ≤ Parameter.denominator normalized time := by
  have first : minimum ≤ Parameter.denominator matrix cell.lower := by
    rewrite [matrix_eq, parameterMatrix_denominator, minimum_eq]
    exact floor_le index start finish cell cell.lower ⟨Basic.le_refl _, cell.ordered.le⟩
  have last : minimum ≤ Parameter.denominator matrix cell.upper := by
    rewrite [matrix_eq, parameterMatrix_denominator, minimum_eq]
    exact floor_le index start finish cell cell.upper ⟨cell.ordered.le, Basic.le_refl _⟩
  rewrite [normalized_eq]
  exact Parameter.normalize_floor_le matrix cell.lower cell.upper minimum time first last inside

/-- The actual partition cell makes the retained normalized denominator uniformly positive, including both endpoints. -/
theorem normalized_positive (start finish : Canonical) (actual : AxisPartition 0 1 (cuts start finish))
    (oriented : start.re * finish.im - start.im * finish.re ≠ 0)
    {cell : Interval} (member : cell ∈ actual.intervals) (matrix normalized : Matrix2 Rational)
    (matrix_eq : matrix = parameterMatrix (quadrant start finish cell) start finish)
    (normalized_eq : normalized = Parameter.normalize matrix cell.lower cell.upper)
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) : 0 < Parameter.denominator normalized time :=
  (floor_positive start finish actual oriented member).trans_le
    (normalized_floor_le start finish _ cell matrix normalized matrix_eq normalized_eq _ rfl time inside)

/-- A proper original partition cell and oriented segment have genuinely positive source and image widths. -/
theorem normalized_widths_positive (start finish : Canonical) (actual : AxisPartition 0 1 (cuts start finish))
    (oriented : 0 < start.re * finish.im - start.im * finish.re)
    {cell : Interval} (member : cell ∈ actual.intervals) (matrix : Matrix2 Rational)
    (matrix_eq : matrix = parameterMatrix (quadrant start finish cell) start finish) :
    0 < cell.upper - cell.lower ∧ 0 < Parameter.value matrix cell.upper - Parameter.value matrix cell.lower := by
  have determinant : 0 < matrix.determinant := by
    rewrite [matrix_eq, parameterMatrix_determinant]
    exact oriented
  have first : 0 < Parameter.denominator matrix cell.lower := by
    rewrite [matrix_eq, parameterMatrix_denominator]
    exact radius_positive start finish actual oriented.ne' member _ ⟨Basic.le_refl _, cell.ordered.le⟩
  have last : 0 < Parameter.denominator matrix cell.upper := by
    rewrite [matrix_eq, parameterMatrix_denominator]
    exact radius_positive start finish actual oriented.ne' member _ ⟨cell.ordered.le, Basic.le_refl _⟩
  exact ⟨Arithmetic.sub_pos_direct cell.ordered,
    Parameter.image_width_positive matrix cell.lower cell.upper determinant first last cell.ordered⟩

/-- Genuine quotient tangents derive the normalized coefficient chain for both original retained curve preparations.

The canonical endpoints are actual readings of the original parameter,
and the supplied normalized matrix is the computed endpoint normalization.
Neither a desired coefficient identity nor any sample or period equality
is a premise.
-/
theorem project_normalized_coefficient (source canonical : RationalCurve) (matrix normalized : Matrix2 Rational)
    (index : Quadrant) (start finish : Canonical) (source_eq : source = segment start finish)
    (matrix_eq : matrix = parameterMatrix index start finish) (canonical_eq : canonical = diamondSide index)
    {first last canonicalFirst canonicalLast : Rational}
    (original : RationalCurve.Turning.Prepared source first last)
    (target : RationalCurve.Turning.Prepared (project source matrix) first last)
    (canonicalPrepared : RationalCurve.Turning.Prepared canonical canonicalFirst canonicalLast)
    (normalized_eq : normalized = Parameter.normalize matrix first last)
    (initial_eq : Parameter.value matrix first = canonicalFirst)
    (terminal_eq : Parameter.value matrix last = canonicalLast)
    (parameter time : Rational) (initial : Parameter.denominator matrix first ≠ 0)
    (terminal : Parameter.denominator matrix last ≠ 0)
    (defined : Parameter.denominator matrix (first + (last - first) * time) ≠ 0) :
    target.turningCoefficient parameter time =
      canonicalPrepared.turningCoefficient parameter (Parameter.value normalized time) *
        (⟨Parameter.derivative normalized time, 0⟩ : Canonical) := by
  have mapped := Parameter.normalize_value matrix first last time initial terminal defined
  have derivative := Parameter.normalize_derivative matrix first last time initial terminal
  rewrite [← normalized_eq, initial_eq, terminal_eq] at mapped derivative
  have eta := project_diamondSide_eta source canonical matrix index start finish source_eq matrix_eq canonical_eq
    original target canonicalPrepared parameter (first + (last - first) * time) defined
  dsimp only [RationalCurve.Turning.Prepared.turningCoefficient]
  rewrite [eta, mapped]
  let reading := Differential.eta
    (canonicalPrepared.position parameter
      (canonicalFirst + (canonicalLast - canonicalFirst) * Parameter.value normalized time))
    (canonicalPrepared.tangent parameter
      (canonicalFirst + (canonicalLast - canonicalFirst) * Parameter.value normalized time))
  apply Gaussian.Basic.ext
  · change (last - first) * (Parameter.derivative matrix (first + (last - first) * time) * reading) =
      ((canonicalLast - canonicalFirst) * reading) * Parameter.derivative normalized time - 0 * 0
    calc
      _ = ((last - first) * Parameter.derivative matrix (first + (last - first) * time)) * reading := by ring1
      _ = _ := by rewrite [← derivative]; ring1
  · change 0 = ((canonicalLast - canonicalFirst) * reading) * 0 + 0 * Parameter.derivative normalized time
    ring1

/-- The same true normalized coefficient chain holds for the actual original segment before radial projection. -/
theorem normalized_coefficient (source canonical : RationalCurve) (matrix normalized : Matrix2 Rational)
    (index : Quadrant) (start finish : Canonical) (source_eq : source = segment start finish)
    (matrix_eq : matrix = parameterMatrix index start finish) (canonical_eq : canonical = diamondSide index)
    {first last canonicalFirst canonicalLast : Rational}
    (original : RationalCurve.Turning.Prepared source first last)
    (target : RationalCurve.Turning.Prepared (project source matrix) first last)
    (canonicalPrepared : RationalCurve.Turning.Prepared canonical canonicalFirst canonicalLast)
    (normalized_eq : normalized = Parameter.normalize matrix first last)
    (initial_eq : Parameter.value matrix first = canonicalFirst)
    (terminal_eq : Parameter.value matrix last = canonicalLast)
    (parameter time : Rational) (positive : 0 < parameter)
    (oriented : start.re * finish.im - start.im * finish.re ≠ 0)
    (initial : Parameter.denominator matrix first ≠ 0) (terminal : Parameter.denominator matrix last ≠ 0)
    (defined : Parameter.denominator matrix (first + (last - first) * time) ≠ 0) :
    original.turningCoefficient parameter time =
      canonicalPrepared.turningCoefficient parameter (Parameter.value normalized time) *
        (⟨Parameter.derivative normalized time, 0⟩ : Canonical) := by
  have sourceDomain : source.denominatorAt (first + (last - first) * time) ≠ 0 := by
    rewrite [source_eq]
    exact segment_defined start finish _
  have nonzero : original.position parameter (first + (last - first) * time) ≠ 0 := by
    intro zero
    have pointZero : (⟨(source.point (first + (last - first) * time)).re,
        (source.point (first + (last - first) * time)).im⟩ : Point Rational) = ⟨0, 0⟩ :=
      Point.ext (congrArg Pair.re zero) (congrArg Pair.im zero)
    rewrite [source_eq, ← coordinates_point] at pointZero
    exact coordinates_nonzero start finish oriented _ pointZero
  have eta := project_eta source matrix original target parameter (first + (last - first) * time)
    positive sourceDomain defined nonzero
  have same : original.turningCoefficient parameter time = target.turningCoefficient parameter time := by
    dsimp only [RationalCurve.Turning.Prepared.turningCoefficient]
    rewrite [eta]
    rfl
  exact same.trans (project_normalized_coefficient source canonical matrix normalized index start finish source_eq
    matrix_eq canonical_eq original target canonicalPrepared normalized_eq initial_eq terminal_eq
    parameter time initial terminal defined)

section

variable (start finish : Canonical) (actual : AxisPartition 0 1 (cuts start finish))
variable (oriented : 0 < start.re * finish.im - start.im * finish.re)
variable {cell : Interval} (member : cell ∈ actual.intervals)
variable (source canonical : RationalCurve) (matrix normalized : Matrix2 Rational) (minimum : Rational)
variable (source_eq : source = segment start finish)
variable (matrix_eq : matrix = parameterMatrix (quadrant start finish cell) start finish)
variable (normalized_eq : normalized = Parameter.normalize matrix cell.lower cell.upper)
variable (minimum_eq : minimum = floor (quadrant start finish cell) start finish cell)
variable (canonical_eq : canonical = diamondSide (quadrant start finish cell))
variable {canonicalFirst canonicalLast : Rational}
variable (original : RationalCurve.Turning.Prepared source cell.lower cell.upper)
variable (target : RationalCurve.Turning.Prepared (project source matrix) cell.lower cell.upper)
variable (canonicalPrepared : RationalCurve.Turning.Prepared canonical canonicalFirst canonicalLast)
variable (initial_eq : Parameter.value matrix cell.lower = canonicalFirst)
variable (terminal_eq : Parameter.value matrix cell.upper = canonicalLast)
variable (parameter : Rational) (positive : 0 < parameter)

include actual oriented member matrix_eq normalized_eq minimum_eq

/-- The same original partition and endpoint floor certify the supplied matrix on the whole unit interval. -/
private theorem normalized_bounds :
    0 < minimum ∧ (∀ time, 0 ≤ time → time ≤ 1 → minimum ≤ Parameter.denominator normalized time) := by
  have floorPositive := floor_positive start finish actual oriented.ne' member
  rewrite [← minimum_eq] at floorPositive
  exact ⟨floorPositive, fun time lower upper => normalized_floor_le start finish _ cell matrix normalized
    matrix_eq normalized_eq minimum minimum_eq time ⟨lower, upper⟩⟩

include source_eq canonical_eq initial_eq terminal_eq positive target

/-- Actual radial geometry and both whole-cell admissions bound the same original finite program samples.

The source is the original segment, before its positive radial projection.
The canonical program is admitted on its actual mapped endpoint interval.
Both derivative bounds use the supplied normalized matrix and the same
retained original endpoint floor; neither program or allowance is rebuilt.
-/
theorem normalized_sample_le (canonicalProgram sourceProgram : RefinementProgram)
    (canonicalAdmitted : canonicalProgram.Admits (canonicalPrepared.turningCoefficient parameter))
    (sourceAdmitted : sourceProgram.Admits (original.turningCoefficient parameter)) (stage : Nat) :
    Gaussian.Norm.Basic.normSq
      ((canonicalProgram.model stage).integralSample - (sourceProgram.model stage).integralSample) ≤
        quarterRadius
          (4 * ((normalized.determinant ^ 2 / minimum ^ 4) * canonicalProgram.errorScale +
            sourceProgram.errorScale)) stage := by
  have bounds := normalized_bounds start finish actual oriented member matrix normalized minimum
    matrix_eq normalized_eq minimum_eq
  have originalFloor (time : Rational) (inside : cell.lower ≤ time ∧ time ≤ cell.upper) :
      minimum ≤ Parameter.denominator matrix time := by
    rewrite [matrix_eq, parameterMatrix_denominator, minimum_eq]
    exact floor_le _ start finish cell time inside
  have firstPositive := bounds.1.trans_le
    (originalFloor cell.lower ⟨Basic.le_refl _, cell.ordered.le⟩)
  have lastPositive := bounds.1.trans_le
    (originalFloor cell.upper ⟨cell.ordered.le, Basic.le_refl _⟩)
  have normalizedPositive (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 < Parameter.denominator normalized time := bounds.1.trans_le (bounds.2 time lower upper)
  have endpoints : Parameter.value normalized 0 = 0 ∧ Parameter.value normalized 1 = 1 := by
    rewrite [normalized_eq]
    exact ⟨Parameter.normalize_initial matrix cell.lower cell.upper firstPositive.ne',
      Parameter.normalize_terminal matrix cell.lower cell.upper lastPositive.ne'⟩
  have inside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 ≤ Parameter.value normalized time ∧ Parameter.value normalized time ≤ 1 := by
    rewrite [normalized_eq]
    exact Parameter.normalize_inside matrix cell.lower cell.upper time firstPositive lastPositive ⟨lower, upper⟩
  have chain (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      original.turningCoefficient parameter time =
        canonicalPrepared.turningCoefficient parameter (Parameter.value normalized time) *
          (⟨Parameter.derivative normalized time, 0⟩ : Canonical) := by
    have defined := normalizedPositive time lower upper
    rewrite [normalized_eq, Parameter.normalize_denominator] at defined
    exact normalized_coefficient source canonical matrix normalized _ start finish source_eq matrix_eq canonical_eq
      original target canonicalPrepared normalized_eq initial_eq terminal_eq parameter time positive oriented.ne'
      firstPositive.ne' lastPositive.ne' defined.ne'
  exact canonicalAdmitted.reparameterization_sample_le sourceAdmitted
    (Parameter.value normalized) (Parameter.derivative normalized) endpoints.1 endpoints.2 inside
    (normalized.determinant ^ 2 / minimum ^ 4) (normalized.determinant ^ 2 / minimum ^ 4)
    ((normalized.determinant * normalized.c) ^ 2 / minimum ^ 6)
    (Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.pow_pos_direct bounds.1 4).le)
    (Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.pow_pos_direct bounds.1 6).le)
    (fun time lower upper =>
      Parameter.derivative_square_le normalized time minimum bounds.1 (bounds.2 time lower upper))
    (fun x y xl xu yl yu => Parameter.displacement_square_le normalized x y minimum bounds.1
      (bounds.2 x xl xu) (bounds.2 y yl yu))
    (fun x y xl xu yl yu => Parameter.remainder_square_le normalized x y minimum bounds.1
      (bounds.2 x xl xu) (bounds.2 y yl yu)) chain stage

/-- The derived original radial-cell sample estimate compares both retained actual program outputs.

The only executable inputs are the original programs and the retained
normalized matrix/floor used in the quantitative bound. The geometry and
both whole-cell admissions establish that bound; no source-period reading
or winding is used to supply the comparison.
-/
def normalized_output_equivalent (canonicalProgram sourceProgram : RefinementProgram)
    (canonicalAdmitted : canonicalProgram.Admits (canonicalPrepared.turningCoefficient parameter))
    (sourceAdmitted : sourceProgram.Admits (original.turningCoefficient parameter)) :
    Purelib.Approximation.Gaussian.Equivalence.NamedEquivalent canonicalProgram.output.name sourceProgram.output.name :=
  let bound := normalized.determinant ^ 2 / minimum ^ 4
  have minimumPositive := (normalized_bounds start finish actual oriented member matrix normalized
    minimum matrix_eq normalized_eq minimum_eq).1
  Purelib.Integration.Program.Comparison.refinementProgram_output_equivalent_of_samples_close
    canonicalProgram sourceProgram (4 * (bound * canonicalProgram.errorScale + sourceProgram.errorScale))
    (Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct
          (Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.pow_pos_direct minimumPositive 4).le)
          canonicalProgram.errorScale_nonneg) sourceProgram.errorScale_nonneg))
    (normalized_sample_le start finish actual oriented member source canonical matrix normalized minimum source_eq
      matrix_eq normalized_eq minimum_eq canonical_eq original target canonicalPrepared initial_eq terminal_eq
      parameter positive canonicalProgram sourceProgram canonicalAdmitted sourceAdmitted)

end

/-- Reassemble the actual ordered radial-cell program banks from their derived geometric comparisons.

All finite banks are supplied original stored vectors. Each actual cell
adopts its original source, projected and canonical preparations, matrix,
normalized matrix and endpoint floor. Genuine admissions at the same
bounded occurrence derive the head comparison. The original combination
operation retains both tail folds once; no desired bank balance is assumed.
-/
def normalized_bank_compare (start finish : Canonical) (actual : AxisPartition 0 1 (cuts start finish))
    (oriented : 0 < start.re * finish.im - start.im * finish.re)
    (source : RationalCurve) (source_eq : source = segment start finish)
    (canonical : VectorData RationalCurve actual.count)
    (matrices normalized : VectorData (Matrix2 Rational) actual.count)
    (minimums : VectorData Rational actual.count)
    (matrix_eq : ∀ index, matrices index = parameterMatrix
      (quadrant start finish (cellAt actual index)) start finish)
    (normalized_eq : ∀ index, normalized index =
      Parameter.normalize (matrices index) (cellAt actual index).lower (cellAt actual index).upper)
    (minimum_eq : ∀ index, minimums index =
      floor (quadrant start finish (cellAt actual index)) start finish (cellAt actual index))
    (canonical_eq : ∀ index, canonical index = diamondSide (quadrant start finish (cellAt actual index)))
    (originals : DependentVector (fun index : Fin actual.count =>
      RationalCurve.Turning.Prepared source (cellAt actual index).lower (cellAt actual index).upper))
    (targets : DependentVector (fun index : Fin actual.count =>
      RationalCurve.Turning.Prepared (project source (matrices index))
        (cellAt actual index).lower (cellAt actual index).upper))
    (canonicals : DependentVector (fun index : Fin actual.count =>
      RationalCurve.Turning.Prepared (canonical index)
        (Parameter.value (matrices index) (cellAt actual index).lower)
        (Parameter.value (matrices index) (cellAt actual index).upper)))
    (parameter : Rational) (positive : 0 < parameter)
    (canonicalPrograms sourcePrograms : VectorData RefinementProgram actual.count)
    (canonicalAdmitted : ∀ index, (canonicalPrograms index).Admits
      ((canonicals.get index).turningCoefficient parameter))
    (sourceAdmitted : ∀ index, (sourcePrograms index).Admits
      ((originals.get index).turningCoefficient parameter)) :
    RefinementProgram.OutputSumComparison
      ((List.ofFn (fun index : Fin actual.count => index)).map (fun index => canonicalPrograms index))
      ((List.ofFn (fun index : Fin actual.count => index)).map (fun index => sourcePrograms index)) :=
  let indices := List.ofFn (fun index : Fin actual.count => index)
  RefinementProgram.outputSum_map_compare (fun index => canonicalPrograms index) (fun index => sourcePrograms index)
    (fun index first last first_eq last_eq =>
      normalized_output_equivalent start finish actual oriented (cellAt_mem actual index)
        source (canonical index) (matrices index) (normalized index) (minimums index) source_eq (matrix_eq index)
        (normalized_eq index) (minimum_eq index) (canonical_eq index) (originals.get index) (targets.get index)
        (canonicals.get index) rfl rfl parameter positive first last
        (first_eq.symm ▸ canonicalAdmitted index) (last_eq.symm ▸ sourceAdmitted index)) indices

/-- The same original radial floor bounds its actual affine-restricted matrix without image-span normalization. -/
theorem restricted_floor_le (start finish : Canonical) (index : Quadrant) (cell : Interval)
    (matrix restricted : Matrix2 Rational) (matrix_eq : matrix = parameterMatrix index start finish)
    (restricted_eq : restricted = Parameter.restrict matrix cell.lower cell.upper)
    (minimum : Rational) (minimum_eq : minimum = floor index start finish cell)
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    minimum ≤ Parameter.denominator restricted time := by
  have initial : minimum ≤ Parameter.denominator matrix cell.lower := by
    rewrite [matrix_eq, parameterMatrix_denominator, minimum_eq]
    exact floor_le index start finish cell cell.lower ⟨Basic.le_refl _, cell.ordered.le⟩
  have terminal : minimum ≤ Parameter.denominator matrix cell.upper := by
    rewrite [matrix_eq, parameterMatrix_denominator, minimum_eq]
    exact floor_le index start finish cell cell.upper ⟨cell.ordered.le, Basic.le_refl _⟩
  rewrite [restricted_eq]
  exact Parameter.restrict_floor_le matrix cell.lower cell.upper minimum time initial terminal inside

/-- Genuine projected tangents give the actual canonical unit-side coefficient under affine restriction.

The same retained source, projected and canonical preparations supply all
point and tangent readings. The affine-restricted matrix may have zero or
negative determinant. No image-width division or orientation is used.
-/
theorem project_restricted_coefficient (source canonical : RationalCurve) (matrix restricted : Matrix2 Rational)
    (index : Quadrant) (start finish : Canonical) (source_eq : source = segment start finish)
    (matrix_eq : matrix = parameterMatrix index start finish) (canonical_eq : canonical = diamondSide index)
    {first last : Rational} (original : RationalCurve.Turning.Prepared source first last)
    (target : RationalCurve.Turning.Prepared (project source matrix) first last)
    (canonicalPrepared : RationalCurve.Turning.Prepared canonical 0 1)
    (restricted_eq : restricted = Parameter.restrict matrix first last) (parameter time : Rational)
    (defined : Parameter.denominator matrix (first + (last - first) * time) ≠ 0) :
    target.turningCoefficient parameter time =
      canonicalPrepared.turningCoefficient parameter (Parameter.value restricted time) *
        (⟨Parameter.derivative restricted time, 0⟩ : Canonical) := by
  have eta := project_diamondSide_eta source canonical matrix index start finish source_eq matrix_eq canonical_eq
    original target canonicalPrepared parameter (first + (last - first) * time) defined
  have coordinate (value : Rational) : 0 + (1 - 0) * value = value := by ring1
  dsimp only [RationalCurve.Turning.Prepared.turningCoefficient]
  rewrite [coordinate, eta, restricted_eq, Parameter.restrict_value]
  let reading := Differential.eta
    (canonicalPrepared.position parameter (Parameter.value matrix (first + (last - first) * time)))
    (canonicalPrepared.tangent parameter (Parameter.value matrix (first + (last - first) * time)))
  apply Gaussian.Basic.ext
  · change (last - first) * (Parameter.derivative matrix (first + (last - first) * time) * reading) =
      ((1 - 0) * reading) * Parameter.derivative (Parameter.restrict matrix first last) time - 0 * 0
    rewrite [Parameter.restrict_derivative]
    ring1
  · change 0 = ((1 - 0) * reading) * 0 + 0 * Parameter.derivative (Parameter.restrict matrix first last) time
    ring1

/-- The actual original segment has the same signed canonical coefficient when its current position is nonzero.

Actual radial scaling and its true derivative cancel in the turning form.
The remaining signed factor is the derivative of the retained restricted
matrix. Descending and constant side parameters require no special case.
-/
theorem restricted_coefficient (source canonical : RationalCurve) (matrix restricted : Matrix2 Rational)
    (index : Quadrant) (start finish : Canonical) (source_eq : source = segment start finish)
    (matrix_eq : matrix = parameterMatrix index start finish) (canonical_eq : canonical = diamondSide index)
    {first last : Rational} (original : RationalCurve.Turning.Prepared source first last)
    (target : RationalCurve.Turning.Prepared (project source matrix) first last)
    (canonicalPrepared : RationalCurve.Turning.Prepared canonical 0 1)
    (restricted_eq : restricted = Parameter.restrict matrix first last) (parameter time : Rational)
    (positive : 0 < parameter) (defined : Parameter.denominator matrix (first + (last - first) * time) ≠ 0)
    (nonzero : coordinates start finish (first + (last - first) * time) ≠ ⟨0, 0⟩) :
    original.turningCoefficient parameter time =
      canonicalPrepared.turningCoefficient parameter (Parameter.value restricted time) *
        (⟨Parameter.derivative restricted time, 0⟩ : Canonical) := by
  have sourceDomain : source.denominatorAt (first + (last - first) * time) ≠ 0 := by
    rewrite [source_eq]
    exact segment_defined start finish _
  have positionNonzero : original.position parameter (first + (last - first) * time) ≠ 0 := by
    intro zero
    have pointZero : (⟨(source.point (first + (last - first) * time)).re,
        (source.point (first + (last - first) * time)).im⟩ : Point Rational) = ⟨0, 0⟩ :=
      Point.ext (congrArg Pair.re zero) (congrArg Pair.im zero)
    rewrite [source_eq, ← coordinates_point] at pointZero
    exact nonzero pointZero
  have eta := project_eta source matrix original target parameter (first + (last - first) * time)
    positive sourceDomain defined positionNonzero
  have same : original.turningCoefficient parameter time = target.turningCoefficient parameter time := by
    dsimp only [RationalCurve.Turning.Prepared.turningCoefficient]
    rewrite [eta]
    rfl
  exact same.trans (project_restricted_coefficient source canonical matrix restricted index start finish
    source_eq matrix_eq canonical_eq original target canonicalPrepared restricted_eq parameter time defined)

/-- The original signed-cell bridge scale is nonnegative under its denominator and program error bounds. -/
private theorem signedCellScale_nonneg
    (determinant minimum displacement canonicalError intervalError sourceError : Rational)
    (positive : 0 < minimum) (canonicalNonneg : 0 ≤ canonicalError) (intervalNonneg : 0 ≤ intervalError)
    (sourceNonneg : 0 ≤ sourceError) :
    0 ≤ 8 * ((determinant ^ 2 / minimum ^ 4 + displacement ^ 2) * canonicalError + intervalError + sourceError) := by
  have derivativeNonneg := Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct determinant)
    (Arithmetic.pow_pos_direct positive 4).le
  have combinedNonneg := Arithmetic.add_le_add_direct derivativeNonneg (Arithmetic.sq_nonneg_direct displacement)
  have scaledNonneg := Arithmetic.mul_nonneg_direct combinedNonneg canonicalNonneg
  have totalNonneg := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct scaledNonneg intervalNonneg) sourceNonneg
  exact Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 8) totalNonneg

section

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

include member

omit member in
/-- The actual cell's affine coordinate stays in that same original closed cell. -/
theorem restricted_inside (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    cell.lower ≤ cell.lower + (cell.upper - cell.lower) * time ∧
      cell.lower + (cell.upper - cell.lower) * time ≤ cell.upper := by
  have contained := coordinate_between ⟨Basic.le_refl _, cell.ordered.le⟩
    ⟨cell.ordered.le, Basic.le_refl _⟩ inside
  change cell.lower ≤ cell.lower + time * (cell.upper - cell.lower) ∧
    cell.lower + time * (cell.upper - cell.lower) ≤ cell.upper at contained
  rewrite [show cell.lower + time * (cell.upper - cell.lower) =
    cell.lower + (cell.upper - cell.lower) * time by ring1] at contained
  exact contained

include source_eq comparison

/-- The same original independent scan certifies nonvanishing at every retained cell coordinate. -/
private theorem restricted_nonzero (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    coordinates start finish (cell.lower + (cell.upper - cell.lower) * time) ≠ ⟨0, 0⟩ := by
  have originalInside := restricted_inside (cell := cell) time inside
  have bounds := actual.interval_bounds member
  exact coordinates_nonzero_of_comparison start finish source source_eq whole parameter comparison _
    ⟨bounds.1.trans originalInside.1, originalInside.2.trans bounds.2⟩

include matrix_eq restricted_eq minimum_eq

/-- The original scanner and endpoint floor certify the same restricted matrix on its whole unit cell. -/
theorem restricted_bounds :
    0 < minimum ∧ (∀ time, 0 ≤ time → time ≤ 1 → minimum ≤ Parameter.denominator restricted time) := by
  have bounds := actual.interval_bounds member
  have first := coordinates_nonzero_of_comparison start finish source source_eq whole parameter comparison cell.lower
    ⟨bounds.1, cell.ordered.le.trans bounds.2⟩
  have last := coordinates_nonzero_of_comparison start finish source source_eq whole parameter comparison cell.upper
    ⟨bounds.1.trans cell.ordered.le, bounds.2⟩
  have floorPositive := floor_positive_of_coordinates start finish actual member first last
  rewrite [← minimum_eq] at floorPositive
  exact ⟨floorPositive, fun time lower upper => restricted_floor_le start finish _ cell matrix restricted
    matrix_eq restricted_eq minimum minimum_eq time ⟨lower, upper⟩⟩

include canonical_eq target positive

/-- Actual signed radial geometry compares interval and physical program samples without an orientation premise.

Three genuine admissions use the original full canonical side, its actual
possibly reversed or degenerate endpoint interval, and the physical cell.
The same scanner supplies zero exclusion; actual quotient tangents and
whole-cell denominator floors pay the finite primitive estimate.
-/
theorem restricted_sample_le (canonicalProgram intervalProgram sourceProgram : RefinementProgram)
    (canonicalAdmitted : canonicalProgram.Admits (canonicalWhole.turningCoefficient parameter))
    (intervalAdmitted : intervalProgram.Admits (canonicalPart.turningCoefficient parameter))
    (sourceAdmitted : sourceProgram.Admits (original.turningCoefficient parameter)) (stage : Nat) :
    Gaussian.Norm.Basic.normSq
      ((intervalProgram.model stage).integralSample - (sourceProgram.model stage).integralSample) ≤
        quarterRadius
          (8 * ((restricted.determinant ^ 2 / minimum ^ 4 +
              (Parameter.value matrix cell.upper - Parameter.value matrix cell.lower) ^ 2) *
            canonicalProgram.errorScale + intervalProgram.errorScale + sourceProgram.errorScale)) stage := by
  have bounds := restricted_bounds start finish actual member source matrix restricted minimum source_eq
    matrix_eq restricted_eq minimum_eq whole parameter comparison
  have nonzero (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :=
    restricted_nonzero start finish actual member source source_eq whole parameter comparison time inside
  have domain (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
      Parameter.denominator matrix (cell.lower + (cell.upper - cell.lower) * time) ≠ 0 := by
    have actualPositive := bounds.1.trans_le (bounds.2 time inside.1 inside.2)
    rewrite [restricted_eq, Parameter.restrict_denominator] at actualPositive
    exact actualPositive.ne'
  have range (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 ≤ Parameter.value restricted time ∧ Parameter.value restricted time ≤ 1 := by
    rewrite [restricted_eq, Parameter.restrict_value, matrix_eq]
    exact parameter_between_of_coordinates start finish actual member _
      (restricted_inside (cell := cell) time ⟨lower, upper⟩)
      (nonzero time ⟨lower, upper⟩)
  have intervalChain (time : Rational) (_ : 0 ≤ time) (_ : time ≤ 1) :
      canonicalPart.turningCoefficient parameter time =
        canonicalWhole.turningCoefficient parameter
          (Parameter.value matrix cell.lower +
            (Parameter.value matrix cell.upper - Parameter.value matrix cell.lower) * time) *
          (⟨Parameter.value matrix cell.upper - Parameter.value matrix cell.lower, 0⟩ : Canonical) := by
    have first : 0 + (1 - 0) * Parameter.value matrix cell.lower = Parameter.value matrix cell.lower := by ring1
    have last : 0 + (1 - 0) * Parameter.value matrix cell.upper = Parameter.value matrix cell.upper := by ring1
    have chain := canonicalWhole.turningCoefficient_restrict
      (Parameter.value matrix cell.lower) (Parameter.value matrix cell.upper) parameter time
    rewrite [first, last] at chain
    exact (canonicalPart.turningCoefficient_congr
      (canonicalWhole.restrict (Parameter.value matrix cell.lower) (Parameter.value matrix cell.upper))
      rfl rfl rfl parameter time).trans chain
  have chain (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    restricted_coefficient source canonical matrix restricted _ start finish source_eq matrix_eq canonical_eq
      original target canonicalWhole restricted_eq parameter time positive (domain time ⟨lower, upper⟩)
        (nonzero time ⟨lower, upper⟩)
  have endpoints := Parameter.restrict_endpoints matrix cell.lower cell.upper
  rewrite [← restricted_eq] at endpoints
  exact RefinementProgram.Admits.interval_reparameterization_sample_le canonicalAdmitted intervalAdmitted sourceAdmitted
    (Parameter.value restricted) (Parameter.derivative restricted)
    (Parameter.value matrix cell.lower) (Parameter.value matrix cell.upper) endpoints.1 endpoints.2 range
    (restricted.determinant ^ 2 / minimum ^ 4) (restricted.determinant ^ 2 / minimum ^ 4)
    ((restricted.determinant * restricted.c) ^ 2 / minimum ^ 6)
    (Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.pow_pos_direct bounds.1 4).le)
    (Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.pow_pos_direct bounds.1 6).le)
    (fun time lower upper => Parameter.derivative_square_le restricted time minimum bounds.1
      (bounds.2 time lower upper))
    (fun x y xl xu yl yu => Parameter.displacement_square_le restricted x y minimum bounds.1
      (bounds.2 x xl xu) (bounds.2 y yl yu))
    (fun x y xl xu yl yu => Parameter.remainder_square_le restricted x y minimum bounds.1
      (bounds.2 x xl xu) (bounds.2 y yl yu)) intervalChain chain stage

/-- The derived signed-cell estimate compares both retained output observations without reconstructing either program.

The three actual admitted programs and two supplied output observations
remain unchanged. The original finite sample estimate pays independent
requests on those same observations; no source-period equality, winding
reading or output factory is used to supply the comparison.
-/
def restricted_output_equivalent (canonicalProgram intervalProgram sourceProgram : RefinementProgram)
    (canonicalAdmitted : canonicalProgram.Admits (canonicalWhole.turningCoefficient parameter))
    (intervalAdmitted : intervalProgram.Admits (canonicalPart.turningCoefficient parameter))
    (sourceAdmitted : sourceProgram.Admits (original.turningCoefficient parameter))
    (intervalOutput sourceOutput : CoherentNamed)
    (intervalOriginal : intervalOutput = intervalProgram.output)
    (sourceOriginal : sourceOutput = sourceProgram.output) :
    Purelib.Approximation.Gaussian.Equivalence.NamedEquivalent intervalOutput.name sourceOutput.name := by
  have bounds := restricted_bounds start finish actual member source matrix restricted minimum source_eq
    matrix_eq restricted_eq minimum_eq whole parameter comparison
  let derivativeBound : Rational := restricted.determinant ^ 2 / minimum ^ 4
  let displacement : Rational := Parameter.value matrix cell.upper - Parameter.value matrix cell.lower
  let transportedScale : Rational := (derivativeBound + displacement ^ 2) * canonicalProgram.errorScale
  let scale : Rational := 8 * (transportedScale + intervalProgram.errorScale + sourceProgram.errorScale)
  have scaleNonneg : 0 ≤ scale := signedCellScale_nonneg restricted.determinant minimum displacement
    canonicalProgram.errorScale intervalProgram.errorScale sourceProgram.errorScale bounds.1
    canonicalProgram.errorScale_nonneg intervalProgram.errorScale_nonneg sourceProgram.errorScale_nonneg
  exact Purelib.Integration.Program.Comparison.outputs_equivalent_of_samples_close intervalProgram sourceProgram
    intervalOutput sourceOutput intervalOriginal sourceOriginal scale scaleNonneg
    (restricted_sample_le start finish actual member source canonical matrix restricted minimum source_eq
      matrix_eq restricted_eq minimum_eq canonical_eq whole original target canonicalWhole canonicalPart
      parameter positive comparison canonicalProgram intervalProgram sourceProgram
      canonicalAdmitted intervalAdmitted sourceAdmitted)

/-- A genuine signed radial cell compares its original physical sample directly with one retained canonical primitive.

The supplied original canonical cell and its actual singleton/payment
certificates determine the finite primitive. The original coordinate map,
denominator floor and independent scanner derive all parameter-change
conditions. No auxiliary interval program or source-period reading is used.
-/
theorem restricted_primitive_sample_le (canonicalProgram sourceProgram : RefinementProgram)
    (sourceAdmitted : sourceProgram.Admits (original.turningCoefficient parameter))
    (stage : Nat) (canonicalCell : CellModel)
    (canonicalOriginal : (canonicalProgram.model stage).cells = [canonicalCell])
    (canonicalPaid : ∀ time, 0 ≤ time → time ≤ 1 → Gaussian.Norm.Basic.normSq
      (canonicalCell.displacement *
        Purelib.Polynomial.Ascending.Gaussian.Evaluation.eval canonicalCell.polynomial ⟨time, 0⟩ -
          canonicalWhole.turningCoefficient parameter time) ≤ canonicalCell.weightedAllowance) :
    let primitive := DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial canonicalCell)
      Cell.Primitive.unitBox
    Gaussian.Norm.Basic.normSq
      (primitive.value.eval (⟨Parameter.value matrix cell.upper, 0⟩ : Canonical) -
        primitive.value.eval (⟨Parameter.value matrix cell.lower, 0⟩ : Canonical) -
          (sourceProgram.model stage).integralSample) ≤
      quarterRadius
        (4 * (restricted.determinant ^ 2 / minimum ^ 4 * canonicalProgram.errorScale +
          sourceProgram.errorScale)) stage := by
  have bounds := restricted_bounds start finish actual member source matrix restricted minimum source_eq
    matrix_eq restricted_eq minimum_eq whole parameter comparison
  have nonzero (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :=
    restricted_nonzero start finish actual member source source_eq whole parameter comparison time inside
  have domain (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
      Parameter.denominator matrix (cell.lower + (cell.upper - cell.lower) * time) ≠ 0 := by
    have actualPositive := bounds.1.trans_le (bounds.2 time inside.1 inside.2)
    rewrite [restricted_eq, Parameter.restrict_denominator] at actualPositive
    exact actualPositive.ne'
  have range (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 ≤ Parameter.value restricted time ∧ Parameter.value restricted time ≤ 1 := by
    rewrite [restricted_eq, Parameter.restrict_value, matrix_eq]
    exact parameter_between_of_coordinates start finish actual member _
      (restricted_inside (cell := cell) time ⟨lower, upper⟩) (nonzero time ⟨lower, upper⟩)
  have chain (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :=
    restricted_coefficient source canonical matrix restricted _ start finish source_eq matrix_eq canonical_eq
      original target canonicalWhole restricted_eq parameter time positive (domain time ⟨lower, upper⟩)
        (nonzero time ⟨lower, upper⟩)
  have estimate := RefinementProgram.Admits.reparameterization_cell_sample_le (source := canonicalProgram)
    sourceAdmitted (Parameter.value restricted) (Parameter.derivative restricted) range
    (restricted.determinant ^ 2 / minimum ^ 4) (restricted.determinant ^ 2 / minimum ^ 4)
    ((restricted.determinant * restricted.c) ^ 2 / minimum ^ 6)
    (Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.pow_pos_direct bounds.1 4).le)
    (Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.pow_pos_direct bounds.1 6).le)
    (fun time lower upper => Parameter.derivative_square_le restricted time minimum bounds.1
      (bounds.2 time lower upper))
    (fun x y xl xu yl yu => Parameter.displacement_square_le restricted x y minimum bounds.1
      (bounds.2 x xl xu) (bounds.2 y yl yu))
    (fun x y xl xu yl yu => Parameter.remainder_square_le restricted x y minimum bounds.1
      (bounds.2 x xl xu) (bounds.2 y yl yu)) chain stage canonicalCell canonicalOriginal canonicalPaid
  have endpoints := Parameter.restrict_endpoints matrix cell.lower cell.upper
  rewrite [← restricted_eq] at endpoints
  dsimp only at estimate ⊢
  rewrite [endpoints.1, endpoints.2] at estimate
  exact estimate

end

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial
