module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Weights
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
public import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
public import Purelib.Integration.Partition.Interval.Chain
import Purelib.Polynomial.Geometry.Grid.AxisWalks
import Purelib.Data.List.OfFn.Basic
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization
import Purelib.Integration.Program.Comparison
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Tactic.Ring
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

/-!
# Original admitted sources under endpoint weighting

The same two original segment preparations, endpoint weights and parameter
matrix retain actual source programs and output heads. Genuine whole-cell
admissions and the true quotient tangent derive finite sample estimates.
The output adopter consumes both already retained original heads; it does
not prepare a new observation or assume source or winding equality.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line

open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Geometry.Projective.Homography
open Purelib.Geometry.Rational.Box (coordinate_between)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)

variable {parameter : Rational} (start finish : Canonical) (initial terminal : Rational)
  (original : Prepared (segment start finish) 0 1)
  (weighted : Prepared (segment ⟨initial * start.re, initial * start.im⟩
    ⟨terminal * finish.re, terminal * finish.im⟩) 0 1)
  (matrix : Matrix2 Rational) (matrix_eq : matrix = Parameter.endpointWeights initial terminal)
  (positive : 0 < parameter) (initialPositive : 0 < initial) (terminalPositive : 0 < terminal)
  (floor tangentBound remainderBound : Rational) (floor_eq : floor = min initial terminal)
  (tangent_eq : tangentBound = matrix.determinant ^ 2 / floor ^ 4)
  (remainder_eq : remainderBound = (matrix.determinant * matrix.c) ^ 2 / floor ^ 6)
  (originalProgram weightedProgram : RefinementProgram)
  (originalAdmitted : originalProgram.Admits (original.turningCoefficient parameter))
  (weightedAdmitted : weightedProgram.Admits (weighted.turningCoefficient parameter))
  (nonzero : ∀ time, 0 ≤ time → time ≤ 1 → original.position parameter time ≠ 0)

include matrix_eq positive initialPositive terminalPositive floor_eq tangent_eq remainder_eq
include originalAdmitted weightedAdmitted nonzero

/-- Genuine original admissions bound the two actual source samples through the retained weighted parameter.

The retained floor and tangent/remainder bounds have literal equations to
the same original matrix and endpoint weights. Its positive closed-cell
domain, true quotient tangent and genuine angular coefficient chain feed
the original finite primitive estimate; no output or source equality is a
premise. Bound caches may be shared outside actual source-entry callbacks.
-/
theorem weighted_sample_le (stage : Nat) :
    Norm.Basic.normSq ((originalProgram.model stage).integralSample -
      (weightedProgram.model stage).integralSample) ≤
        quarterRadius (4 * (tangentBound * originalProgram.errorScale + weightedProgram.errorScale)) stage := by
  have floorPositive : 0 < floor := (Order.Basic.lt_min initialPositive terminalPositive).trans_eq floor_eq.symm
  have floorAt (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      floor ≤ Parameter.denominator matrix time :=
    (floor_eq.trans_le (Parameter.endpointWeights_floor initial terminal time ⟨lower, upper⟩)).trans_eq
      (congrArg (fun actual : Matrix2 Rational => Parameter.denominator actual time) matrix_eq).symm
  have inside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 ≤ Parameter.value matrix time ∧ Parameter.value matrix time ≤ 1 := by
    have range := Parameter.endpointWeights_inside initial terminal time initialPositive terminalPositive ⟨lower, upper⟩
    have same := congrArg (fun actual : Matrix2 Rational => Parameter.value actual time) matrix_eq
    exact ⟨range.1.trans_eq same.symm, same.trans_le range.2⟩
  have endpoints := Parameter.endpointWeights_endpoints initial terminal initialPositive terminalPositive
  have before : Parameter.value matrix 0 = 0 :=
    (congrArg (fun actual : Matrix2 Rational => Parameter.value actual 0) matrix_eq).trans endpoints.1
  have after : Parameter.value matrix 1 = 1 :=
    (congrArg (fun actual : Matrix2 Rational => Parameter.value actual 1) matrix_eq).trans endpoints.2
  have tangentNonnegative : 0 ≤ tangentBound :=
    (Order.Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct matrix.determinant)
      (Arithmetic.pow_nonneg_direct floorPositive.le 4)).trans_eq tangent_eq.symm
  have remainderNonnegative : 0 ≤ remainderBound :=
    (Order.Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct (matrix.determinant * matrix.c))
      (Arithmetic.pow_nonneg_direct floorPositive.le 6)).trans_eq remainder_eq.symm
  apply originalAdmitted.reparameterization_sample_le weightedAdmitted
    (Parameter.value matrix) (Parameter.derivative matrix) before after inside
    tangentBound tangentBound remainderBound tangentNonnegative remainderNonnegative
  · intro time lower upper
    exact (Parameter.derivative_square_le matrix time floor floorPositive (floorAt time lower upper)).trans_eq
      tangent_eq.symm
  · intro first last firstLower firstUpper lastLower lastUpper
    exact (Parameter.displacement_square_le matrix first last floor floorPositive
      (floorAt first firstLower firstUpper) (floorAt last lastLower lastUpper)).trans_eq
        (congrArg (fun bound : Rational => bound * (first - last) ^ 2) tangent_eq.symm)
  · intro first last firstLower firstUpper lastLower lastUpper
    exact (Parameter.remainder_square_le matrix first last floor floorPositive
      (floorAt first firstLower firstUpper) (floorAt last lastLower lastUpper)).trans_eq
        (congrArg (fun bound : Rational => bound * (first - last) ^ 4) remainder_eq.symm)
  · intro time lower upper
    have range := inside time lower upper
    exact weighted_coefficient start finish initial terminal original weighted matrix matrix_eq positive time
      (floorPositive.trans_le (floorAt time lower upper)).ne'
      (nonzero _ range.1 range.2)

/-- Adopt both original source output heads and derive their operational comparison under actual endpoint weighting.

The supplied heads have their exact original program provenance. Genuine
whole-cell admissions, original models and retained parameter bounds derive
the finite comparison. Neither output factory nor a source/period observer
is reconstructed; the original finite comparison controllers read these
same actual heads and source program owners.
-/
def weighted_output_equivalent (originalOutput weightedOutput : CoherentNamed)
    (originalOutput_eq : originalOutput = originalProgram.output)
    (weightedOutput_eq : weightedOutput = weightedProgram.output) :
    NamedEquivalent originalOutput.name weightedOutput.name :=
  Comparison.outputs_equivalent_of_samples_close originalProgram weightedProgram originalOutput weightedOutput
    originalOutput_eq weightedOutput_eq (4 * (tangentBound * originalProgram.errorScale + weightedProgram.errorScale))
    (Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct
        ((Order.Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct matrix.determinant)
          (Arithmetic.pow_nonneg_direct
            ((Order.Basic.lt_min initialPositive terminalPositive).trans_eq floor_eq.symm).le 4)).trans_eq
          tangent_eq.symm)
        originalProgram.errorScale_nonneg) weightedProgram.errorScale_nonneg))
    (weighted_sample_le start finish initial terminal original weighted matrix matrix_eq positive
      initialPositive terminalPositive floor tangentBound remainderBound floor_eq tangent_eq remainder_eq
      originalProgram weightedProgram originalAdmitted weightedAdmitted nonzero)

/-- Both supplied original source heads and geometric stages compare through their actual endpoint weighting.

The retained observations keep their own controllers and stage owners.
Genuine admissions, the actual endpoint-weight homography and its finite
primitive bound derive the comparison; no output or geometric factory is
replayed and no integral or winding equality is assumed.
-/
def weighted_output_equivalent_ofObservations (originalOutput weightedOutput : CoherentNamed)
    (originalGeometric weightedGeometric : GeometricApproximation)
    (originalOutput_eq : originalOutput = originalProgram.output)
    (weightedOutput_eq : weightedOutput = weightedProgram.output)
    (originalGeometric_eq : originalGeometric = originalProgram.geometric)
    (weightedGeometric_eq : weightedGeometric = weightedProgram.geometric) :
    NamedEquivalent originalOutput.name weightedOutput.name := by
  let scale := 4 * (tangentBound * originalProgram.errorScale + weightedProgram.errorScale)
  have nonnegative : 0 ≤ scale :=
    Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct
        ((Order.Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct matrix.determinant)
          (Arithmetic.pow_nonneg_direct
            ((Order.Basic.lt_min initialPositive terminalPositive).trans_eq floor_eq.symm).le 4)).trans_eq
              tangent_eq.symm)
        originalProgram.errorScale_nonneg) weightedProgram.errorScale_nonneg)
  have samples (stage : Nat) :
      Norm.Basic.normSq (originalGeometric.sample stage - weightedGeometric.sample stage) ≤
        quarterRadius scale stage := by
    rewrite [originalGeometric_eq, weightedGeometric_eq]
    exact weighted_sample_le start finish initial terminal original weighted matrix matrix_eq positive
      initialPositive terminalPositive floor tangentBound remainderBound floor_eq tangent_eq remainder_eq
      originalProgram weightedProgram originalAdmitted weightedAdmitted nonzero stage
  let before := Comparison.output_equivalent_geometric_ofObservations originalProgram originalOutput
    originalGeometric originalOutput_eq originalGeometric_eq
  let after := Comparison.output_equivalent_geometric_ofObservations weightedProgram weightedOutput
    weightedGeometric weightedOutput_eq weightedGeometric_eq
  exact before.trans ((Comparison.geometricNamed_equivalent_of_samples_close
    originalGeometric weightedGeometric scale nonnegative samples).trans after.symm)

omit originalAdmitted weightedAdmitted nonzero tangent_eq remainder_eq

variable (first last : Rational) (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1)
  (imageFirst imageLast : Rational) (imageFirst_eq : imageFirst = Parameter.value matrix first)
  (imageLast_eq : imageLast = Parameter.value matrix last)
  (canonicalInterval : Prepared (segment start finish) imageFirst imageLast)
  (weightedInterval : Prepared (segment ⟨initial * start.re, initial * start.im⟩
    ⟨terminal * finish.re, terminal * finish.im⟩) first last)
  (restricted : Matrix2 Rational) (restricted_eq : restricted = Parameter.restrict matrix first last)
  (intervalTangent intervalRemainder : Rational)
  (intervalTangent_eq : intervalTangent = restricted.determinant ^ 2 / floor ^ 4)
  (intervalRemainder_eq : intervalRemainder = (restricted.determinant * restricted.c) ^ 2 / floor ^ 6)
  (targetProgram : RefinementProgram)
  (wholeAdmitted : originalProgram.Admits (original.turningCoefficient parameter))
  (targetAdmitted : targetProgram.Admits (canonicalInterval.turningCoefficient parameter))
  (intervalAdmitted : weightedProgram.Admits (weightedInterval.turningCoefficient parameter))
  (wholeNonzero : ∀ time, 0 ≤ time → time ≤ 1 → original.position parameter time ≠ 0)

include weighted firstInside lastInside imageFirst_eq imageLast_eq restricted_eq
include intervalTangent_eq intervalRemainder_eq wholeAdmitted targetAdmitted intervalAdmitted wholeNonzero

/-- Genuine original interval admissions compare canonical and weighted source samples through one whole-side primitive.

The same retained source matrix is affinely restricted to the actual
signed endpoints. Its positive denominator floor and genuine derivative,
displacement and remainder bounds feed the original finite primitive
estimate. Actual target endpoint readbacks and both supplied interval
preparations preserve descending and zero-width cases without inversion,
span division or a desired source/output comparison premise.
-/
theorem weighted_interval_sample_le (stage : Nat) :
    Norm.Basic.normSq ((targetProgram.model stage).integralSample -
      (weightedProgram.model stage).integralSample) ≤
        quarterRadius (8 * ((intervalTangent + (imageLast - imageFirst) ^ 2) * originalProgram.errorScale +
          targetProgram.errorScale + weightedProgram.errorScale)) stage := by
  have floorPositive : 0 < floor := (Order.Basic.lt_min initialPositive terminalPositive).trans_eq floor_eq.symm
  have originalFloor (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
      floor ≤ Parameter.denominator matrix time :=
    (floor_eq.trans_le (Parameter.endpointWeights_floor initial terminal time inside)).trans_eq
      (congrArg (fun actual : Matrix2 Rational => Parameter.denominator actual time) matrix_eq).symm
  have floorAt (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      floor ≤ Parameter.denominator restricted time :=
    (Parameter.restrict_floor_le matrix first last floor time (originalFloor first firstInside)
      (originalFloor last lastInside) ⟨lower, upper⟩).trans_eq
        (congrArg (fun actual : Matrix2 Rational => Parameter.denominator actual time) restricted_eq).symm
  have inside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 ≤ Parameter.value restricted time ∧ Parameter.value restricted time ≤ 1 := by
    have range := coordinate_between firstInside lastInside ⟨lower, upper⟩
    rewrite [show first + time * (last - first) = first + (last - first) * time by ring1] at range
    have image := Parameter.endpointWeights_inside initial terminal (first + (last - first) * time)
      initialPositive terminalPositive range
    have same := ((congrArg (fun actual : Matrix2 Rational => Parameter.value actual time) restricted_eq).trans
      (Parameter.restrict_value matrix first last time)).trans
        (congrArg (fun actual : Matrix2 Rational => Parameter.value actual (first + (last - first) * time)) matrix_eq)
    exact ⟨image.1.trans_eq same.symm, same.trans_le image.2⟩
  have endpoints := Parameter.restrict_endpoints matrix first last
  have initial_eq : Parameter.value restricted 0 = imageFirst :=
    ((congrArg (fun actual : Matrix2 Rational => Parameter.value actual 0) restricted_eq).trans endpoints.1).trans
      imageFirst_eq.symm
  have terminal_eq : Parameter.value restricted 1 = imageLast :=
    ((congrArg (fun actual : Matrix2 Rational => Parameter.value actual 1) restricted_eq).trans endpoints.2).trans
      imageLast_eq.symm
  have tangentNonnegative : 0 ≤ intervalTangent :=
    (Order.Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct restricted.determinant)
      (Arithmetic.pow_nonneg_direct floorPositive.le 4)).trans_eq intervalTangent_eq.symm
  have remainderNonnegative : 0 ≤ intervalRemainder :=
    (Order.Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct (restricted.determinant * restricted.c))
      (Arithmetic.pow_nonneg_direct floorPositive.le 6)).trans_eq intervalRemainder_eq.symm
  apply wholeAdmitted.interval_reparameterization_sample_le targetAdmitted intervalAdmitted
    (Parameter.value restricted) (Parameter.derivative restricted) imageFirst imageLast initial_eq terminal_eq inside
    intervalTangent intervalTangent intervalRemainder tangentNonnegative remainderNonnegative
  · intro time lower upper
    exact (Parameter.derivative_square_le restricted time floor floorPositive (floorAt time lower upper)).trans_eq
      intervalTangent_eq.symm
  · intro before after beforeLower beforeUpper afterLower afterUpper
    exact (Parameter.displacement_square_le restricted before after floor floorPositive
      (floorAt before beforeLower beforeUpper) (floorAt after afterLower afterUpper)).trans_eq
        (congrArg (fun bound : Rational => bound * (before - after) ^ 2) intervalTangent_eq.symm)
  · intro before after beforeLower beforeUpper afterLower afterUpper
    exact (Parameter.remainder_square_le restricted before after floor floorPositive
      (floorAt before beforeLower beforeUpper) (floorAt after afterLower afterUpper)).trans_eq
        (congrArg (fun bound : Rational => bound * (before - after) ^ 4) intervalRemainder_eq.symm)
  · intro time _lower _upper
    have unit (point : Rational) : (0 : Rational) + (1 - 0) * point = point := by ring1
    have actual := original.turningCoefficient_restrict imageFirst imageLast parameter time
    rewrite [unit imageFirst, unit imageLast] at actual
    exact (canonicalInterval.turningCoefficient_congr (original.restrict imageFirst imageLast)
      rfl rfl rfl parameter time).trans actual
  · intro time lower upper
    have range := inside time lower upper
    exact weighted_interval_coefficient start finish initial terminal original weighted matrix matrix_eq positive
      first last weightedInterval restricted restricted_eq time (floorPositive.trans_le (floorAt time lower upper)).ne'
      (wholeNonzero _ range.1 range.2)

/-- Adopt both actual interval output heads and derive their comparison from genuine retained source models.

The whole-side primitive, both original interval programs and preparations,
actual signed endpoints and quotient-bound caches are retained operands.
This adopter reads both supplied output heads; it constructs no new source
program, stage, preparation, denominator observation or requested reply.
-/
def weighted_interval_output_equivalent (targetOutput weightedOutput : CoherentNamed)
    (targetOutput_eq : targetOutput = targetProgram.output)
    (weightedOutput_eq : weightedOutput = weightedProgram.output) :
    NamedEquivalent targetOutput.name weightedOutput.name :=
  Comparison.outputs_equivalent_of_samples_close targetProgram weightedProgram targetOutput weightedOutput
    targetOutput_eq weightedOutput_eq
    (8 * ((intervalTangent + (imageLast - imageFirst) ^ 2) * originalProgram.errorScale +
      targetProgram.errorScale + weightedProgram.errorScale))
    (Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct
          (Arithmetic.add_le_add_direct
            ((Order.Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct restricted.determinant)
              (Arithmetic.pow_nonneg_direct
                ((Order.Basic.lt_min initialPositive terminalPositive).trans_eq floor_eq.symm).le 4)).trans_eq
                  intervalTangent_eq.symm)
            (Arithmetic.sq_nonneg_direct (imageLast - imageFirst))) originalProgram.errorScale_nonneg)
          targetProgram.errorScale_nonneg) weightedProgram.errorScale_nonneg))
    (weighted_interval_sample_le start finish initial terminal original weighted matrix matrix_eq positive
      initialPositive terminalPositive floor floor_eq originalProgram weightedProgram
      first last firstInside lastInside imageFirst imageLast imageFirst_eq imageLast_eq
      canonicalInterval weightedInterval
      restricted restricted_eq intervalTangent intervalRemainder intervalTangent_eq intervalRemainder_eq targetProgram
      wholeAdmitted targetAdmitted intervalAdmitted wholeNonzero)

section PartitionChain

omit matrix_eq positive initialPositive terminalPositive floor_eq weighted firstInside lastInside
  imageFirst_eq imageLast_eq restricted_eq intervalTangent_eq intervalRemainder_eq
  wholeAdmitted targetAdmitted intervalAdmitted wholeNonzero

open Purelib.Integration
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions renaming Interval → PartitionCell
open Purelib.Polynomial.Geometry
open Purelib.Polynomial.Geometry.Grid.AxisWalks (IncreasingWalk)
open Purelib.Data.List

/-- The same original adjacent walk remains an exact endpoint chain under its genuine homography values. -/
private theorem weighted_walk_chain (actualMatrix : Matrix2 Rational) {intervals : List PartitionCell} :
    {firstEndpoint lastEndpoint : Rational} → (walk : IncreasingWalk intervals firstEndpoint lastEndpoint) →
      Partition.Interval.Chain (Parameter.value actualMatrix firstEndpoint) (Parameter.value actualMatrix lastEndpoint)
        (walk.edges.map (fun cell => (⟨Parameter.value actualMatrix cell.lower,
          Parameter.value actualMatrix cell.upper⟩ : Partition.Interval)))
  | _, _, .nil _ => .nil _
  | _, _, .cons _ _ tail => .cons (weighted_walk_chain actualMatrix tail)

/-- Cached endpoint-weight images of the same original exhaustive partition retain their actual whole chord chain.

The original adjacent walk supplies every ordered occurrence and its shared
endpoints. Its same retained matrix fixes zero and one by the genuine
positive endpoint weights. Exact cell and interval readbacks transport that
chain to the supplied cached interval bank; no new walk, scan, source or
output is constructed, and no winding or desired source balance is assumed.
-/
theorem weighted_partition_chain (firstWeight lastWeight : Rational) (actualMatrix : Matrix2 Rational)
    (matrixOriginal : actualMatrix = Parameter.endpointWeights firstWeight lastWeight)
    (firstPositive : 0 < firstWeight) (lastPositive : 0 < lastWeight)
    {cuts : List Rational} (actual : AxisPartition 0 1 cuts)
    (actualCells : Fin actual.count → PartitionCell)
    (cellsOriginal : ∀ index, actualCells index =
      actual.intervals[(Fin.cast actual.count_eq index).val]'(Fin.cast actual.count_eq index).isLt)
    (physical : Fin actual.count → Partition.Interval)
    (physicalOriginal : ∀ index, physical index =
      (⟨Parameter.value actualMatrix (actualCells index).lower,
        Parameter.value actualMatrix (actualCells index).upper⟩ : Partition.Interval)) :
    Partition.Interval.Chain 0 1 (List.ofFn physical) := by
  let image (cell : PartitionCell) : Partition.Interval :=
    ⟨Parameter.value actualMatrix cell.lower, Parameter.value actualMatrix cell.upper⟩
  have table : List.ofFn physical = actual.intervals.map image :=
    (OfFn.Basic.ofFn_congr (fun index =>
      (physicalOriginal index).trans (congrArg image (cellsOriginal index)))).trans
        (OfFn.Basic.ofFn_map_cast actual.intervals actual.count_eq image)
  have walkTable : List.ofFn physical = actual.walk.edges.map image :=
    table.trans (congrArg (List.map image) actual.walk_edges.symm)
  have endpoints := Parameter.endpointWeights_endpoints firstWeight lastWeight firstPositive lastPositive
  have firstEndpoint : Parameter.value actualMatrix 0 = 0 :=
    (congrArg (fun value : Matrix2 Rational => Parameter.value value 0) matrixOriginal).trans endpoints.1
  have lastEndpoint : Parameter.value actualMatrix 1 = 1 :=
    (congrArg (fun value : Matrix2 Rational => Parameter.value value 1) matrixOriginal).trans endpoints.2
  have chain := weighted_walk_chain actualMatrix actual.walk
  rewrite [firstEndpoint, lastEndpoint] at chain
  exact Eq.mp (congrArg (Partition.Interval.Chain 0 1) walkTable.symm) chain

end PartitionChain

section WeightedSubsegment

omit matrix_eq positive initialPositive terminalPositive floor_eq weighted firstInside lastInside
  imageFirst_eq imageLast_eq restricted_eq intervalTangent_eq intervalRemainder_eq
  wholeAdmitted targetAdmitted intervalAdmitted wholeNonzero

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn

/-- Two actual endpoint weights identify a signed subsegment's cleared coordinate. -/
private theorem subsegment_coordinate (a b first last initial terminal time image scale : Rational)
    (before : (1 - image) * scale = initial * (1 - time))
    (after : image * scale = terminal * time) :
    initial * (a + first * (b - a)) + time *
      (terminal * (a + last * (b - a)) - initial * (a + first * (b - a))) =
        scale * (a + (first + (last - first) * image) * (b - a)) := by
  calc
    _ = initial * (1 - time) * (a + first * (b - a)) +
        terminal * time * (a + last * (b - a)) := by ring1
    _ = (1 - image) * scale * (a + first * (b - a)) +
        image * scale * (a + last * (b - a)) :=
      congrArg₂ (fun x y : Rational => x * (a + first * (b - a)) + y * (a + last * (b - a)))
        before.symm after.symm
    _ = _ := by ring1

/-- The same quotient derivative identifies the subsegment's true constant coordinate tangent. -/
private theorem subsegment_coordinate_tangent (a b first last initial terminal image scale tangent : Rational)
    (actual : (terminal - initial) * image + scale * tangent = terminal) :
    terminal * (a + last * (b - a)) - initial * (a + first * (b - a)) =
      (terminal - initial) * (a + (first + (last - first) * image) * (b - a)) +
        scale * ((last - first) * tangent) * (b - a) := by
  calc
    _ = (terminal - initial) * (a + first * (b - a)) + terminal * (last - first) * (b - a) := by ring1
    _ = (terminal - initial) * (a + first * (b - a)) +
        ((terminal - initial) * image + scale * tangent) * (last - first) * (b - a) :=
      congrArg (fun x : Rational => (terminal - initial) * (a + first * (b - a)) +
        x * (last - first) * (b - a)) actual.symm
    _ = _ := by ring1

/-- Actual normalized affine position and formal tangent determine a weighted quarter coefficient.

The same supplied preparation may retain a quotient curve and either span
orientation. Its normalized point and tangent equations give the actual
weighted affine path. The canonical preparation, endpoint weights and true
homography domain derive the coefficient; no source or output relation is
assumed and no preparation is constructed.
-/
private theorem weighted_subsegment_coefficient_of_geometry {parameter : Rational}
    (a b weightedFirst weightedLast : Canonical) (first last initial terminal : Rational)
    {curve : RationalCurve} {start stop : Rational}
    (whole : Prepared (segment a b) 0 1) (part : Prepared curve start stop)
    (first_eq : weightedFirst = ⟨initial * ((segment a b).point first).re,
      initial * ((segment a b).point first).im⟩)
    (last_eq : weightedLast = ⟨terminal * ((segment a b).point last).re,
      terminal * ((segment a b).point last).im⟩)
    (actualMatrix : Matrix2 Rational) (matrixOriginal : actualMatrix = Parameter.endpointWeights initial terminal)
    (parameterPositive : 0 < parameter) (time : Rational)
    (defined : Parameter.denominator actualMatrix time ≠ 0)
    (nonzero : whole.position parameter (first + (last - first) * Parameter.value actualMatrix time) ≠ 0)
    (pointOriginal : part.position parameter (start + (stop - start) * time) =
      ⟨weightedFirst.re + time * (weightedLast.re - weightedFirst.re),
        weightedFirst.im + time * (weightedLast.im - weightedFirst.im)⟩)
    (tangentOriginal : Pair.scale (stop - start) (part.tangent parameter (start + (stop - start) * time)) =
      ⟨weightedLast.re - weightedFirst.re, weightedLast.im - weightedFirst.im⟩) :
    part.turningCoefficient parameter time =
      whole.turningCoefficient parameter (first + (last - first) * Parameter.value actualMatrix time) *
        (⟨(last - first) * Parameter.derivative actualMatrix time, 0⟩ : Canonical) := by
  cases matrixOriginal
  have before := Parameter.endpointWeights_scaled_complement initial terminal time defined
  have after := Parameter.endpointWeights_scaled_value initial terminal time defined
  have derivative := Parameter.endpointWeights_scaled_derivative initial terminal time defined
  have position : part.position parameter (start + (stop - start) * time) =
      Pair.scale (Parameter.denominator (Parameter.endpointWeights initial terminal) time)
        (whole.position parameter (first + (last - first) *
          Parameter.value (Parameter.endpointWeights initial terminal) time)) := by
    rewrite [pointOriginal, first_eq, last_eq]
    dsimp only [Prepared.position]
    rewrite [segment_point, segment_point, segment_point]
    apply Pair.ext
    · exact subsegment_coordinate a.re b.re first last initial terminal time _ _ before after
    · exact subsegment_coordinate a.im b.im first last initial terminal time _ _ before after
  have tangent : Pair.scale (stop - start) (part.tangent parameter (start + (stop - start) * time)) =
      Pair.scale (Parameter.denominator (Parameter.endpointWeights initial terminal) time)
          (Pair.scale ((last - first) * Parameter.derivative (Parameter.endpointWeights initial terminal) time)
            (whole.tangent parameter (first + (last - first) *
              Parameter.value (Parameter.endpointWeights initial terminal) time))) +
        Pair.scale (terminal - initial) (whole.position parameter (first + (last - first) *
          Parameter.value (Parameter.endpointWeights initial terminal) time)) := by
    rewrite [tangentOriginal, first_eq, last_eq]
    dsimp only [Prepared.tangent, Prepared.position]
    rewrite [segment_tangent, segment_point, segment_point, segment_point]
    apply Pair.ext
    · exact (subsegment_coordinate_tangent a.re b.re first last initial terminal _ _ _ derivative).trans (by
        dsimp only [Pair.scale, Pair.add_re, Basic.sub_re]; ring1)
    · exact (subsegment_coordinate_tangent a.im b.im first last initial terminal _ _ _ derivative).trans (by
        dsimp only [Pair.scale, Pair.add_im, Basic.sub_im]; ring1)
  have angular := (Differential.scale_radial parameterPositive
    (whole.position parameter (first + (last - first) * Parameter.value
      (Parameter.endpointWeights initial terminal) time))
    (Pair.scale ((last - first) * Parameter.derivative (Parameter.endpointWeights initial terminal) time)
      (whole.tangent parameter (first + (last - first) *
        Parameter.value (Parameter.endpointWeights initial terminal) time))) nonzero
    (Parameter.denominator (Parameter.endpointWeights initial terminal) time) (terminal - initial) defined).trans
      (Differential.tangent_scale ((last - first) *
        Parameter.derivative (Parameter.endpointWeights initial terminal) time) _ _)
  have actualAngular := (congrArg₂ Differential.eta position tangent).trans angular
  have normalized := (Differential.tangent_scale (stop - start)
    (part.position parameter (start + (stop - start) * time))
    (part.tangent parameter (start + (stop - start) * time))).symm.trans actualAngular
  have unit (x : Rational) : (0 : Rational) + (1 - 0) * x = x := by ring1
  dsimp only [Prepared.turningCoefficient]
  rewrite [unit]
  apply Basic.ext
  · change (stop - start) * Differential.eta
      (part.position parameter (start + (stop - start) * time))
      (part.tangent parameter (start + (stop - start) * time)) = _
    rewrite [normalized]
    change _ = ((1 - 0) * _) * _ - 0 * 0
    ring1
  · change (0 : Rational) = _ * 0 + 0 * _
    ring1

/-- True weighted subsegment endpoints determine the angular coefficient through the retained quotient derivative.

Both supplied original preparations retain their formal differential banks.
The signed subinterval, true endpoint weights and supplied matrix equation
identify its rational parameter and derivative. Only the actual denominator
and nonzero source-position domains are required; no source, scan or output
comparison is a premise.
-/
theorem weighted_subsegment_coefficient {parameter : Rational}
    (a b weightedFirst weightedLast : Canonical) (first last initial terminal : Rational)
    (whole : Prepared (segment a b) 0 1) (part : Prepared (segment weightedFirst weightedLast) 0 1)
    (first_eq : weightedFirst = ⟨initial * ((segment a b).point first).re,
      initial * ((segment a b).point first).im⟩)
    (last_eq : weightedLast = ⟨terminal * ((segment a b).point last).re,
      terminal * ((segment a b).point last).im⟩)
    (actualMatrix : Matrix2 Rational) (matrixOriginal : actualMatrix = Parameter.endpointWeights initial terminal)
    (parameterPositive : 0 < parameter) (time : Rational)
    (defined : Parameter.denominator actualMatrix time ≠ 0)
    (nonzero : whole.position parameter (first + (last - first) * Parameter.value actualMatrix time) ≠ 0) :
    part.turningCoefficient parameter time =
      whole.turningCoefficient parameter (first + (last - first) * Parameter.value actualMatrix time) *
        (⟨(last - first) * Parameter.derivative actualMatrix time, 0⟩ : Canonical) := by
  apply weighted_subsegment_coefficient_of_geometry a b weightedFirst weightedLast first last initial terminal
    whole part first_eq last_eq actualMatrix matrixOriginal parameterPositive time defined nonzero
  · dsimp only [Prepared.position]
    rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1, segment_point]
    rfl
  · dsimp only [Prepared.tangent, Pair.scale]
    rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1, segment_tangent]
    apply Pair.ext <;> dsimp only [Basic.sub_re, Basic.sub_im] <;> ring1

open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Ascending.Gaussian

/-- A supplied affine quotient preparation pays its genuine weighted canonical primitive discrepancy.

The actual normalized point and formal tangent equations retain the source
curve, differential and signed span. Positive endpoint weights and true
homography bounds derive the same finite primitive estimate from the
supplied cell and genuine programme admission. No reference preparation,
programme, head or scan is constructed.
-/
public theorem weighted_subsegment_cell_sample_le_of_geometry {parameter : Rational}
    (a b weightedFirst weightedLast : Canonical) (first last initial terminal : Rational)
    {curve : RationalCurve} {start stop : Rational}
    (whole : Prepared (segment a b) 0 1) (part : Prepared curve start stop)
    (first_eq : weightedFirst = ⟨initial * ((segment a b).point first).re,
      initial * ((segment a b).point first).im⟩)
    (last_eq : weightedLast = ⟨terminal * ((segment a b).point last).re,
      terminal * ((segment a b).point last).im⟩)
    (initialInside : 0 ≤ first ∧ first ≤ 1) (terminalInside : 0 ≤ last ∧ last ≤ 1)
    (actualMatrix : Matrix2 Rational) (matrixOriginal : actualMatrix = Parameter.endpointWeights initial terminal)
    (parameterPositive : 0 < parameter) (initialPositive : 0 < initial) (terminalPositive : 0 < terminal)
    (floor tangentBound remainderBound : Rational) (floorOriginal : floor = min initial terminal)
    (tangentOriginal : tangentBound = actualMatrix.determinant ^ 2 / floor ^ 4)
    (remainderOriginal : remainderBound = (actualMatrix.determinant * actualMatrix.c) ^ 2 / floor ^ 6)
    (wholeProgram target : RefinementProgram) (admitted : target.Admits (part.turningCoefficient parameter))

    (pointOriginal : ∀ time, 0 ≤ time → time ≤ 1 →
      part.position parameter (start + (stop - start) * time) =
        ⟨weightedFirst.re + time * (weightedLast.re - weightedFirst.re),
          weightedFirst.im + time * (weightedLast.im - weightedFirst.im)⟩)
    (velocityOriginal : ∀ time, 0 ≤ time → time ≤ 1 →
      Pair.scale (stop - start) (part.tangent parameter (start + (stop - start) * time)) =
        ⟨weightedLast.re - weightedFirst.re, weightedLast.im - weightedFirst.im⟩)
    (wholeNonzero : ∀ time, 0 ≤ time → time ≤ 1 → whole.position parameter time ≠ 0)
    (stage : Nat) (cell : CellModel) (singleton : (wholeProgram.model stage).cells = [cell])
    (paid : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (cell.displacement * Evaluation.eval cell.polynomial ⟨time, 0⟩ -
        whole.turningCoefficient parameter time) ≤ cell.weightedAllowance)
    (primitive : DensePrimitive (Primitive.displacedPolynomial cell) Primitive.unitBox)
    (primitiveOriginal : primitive =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox) :
    Norm.Basic.normSq (primitive.value.eval (⟨last, 0⟩ : Canonical) -
      primitive.value.eval (⟨first, 0⟩ : Canonical) - (target.model stage).integralSample) ≤
      quarterRadius (4 * ((last - first) ^ 2 * tangentBound * wholeProgram.errorScale + target.errorScale)) stage := by
  have floorPositive : 0 < floor :=
    (Order.Basic.lt_min initialPositive terminalPositive).trans_eq floorOriginal.symm
  have floorAt (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      floor ≤ Parameter.denominator actualMatrix time :=
    (floorOriginal.trans_le (Parameter.endpointWeights_floor initial terminal time ⟨lower, upper⟩)).trans_eq
      (congrArg (fun matrix : Matrix2 Rational => Parameter.denominator matrix time) matrixOriginal).symm
  have imageInside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 ≤ Parameter.value actualMatrix time ∧ Parameter.value actualMatrix time ≤ 1 := by
    have actual := Parameter.endpointWeights_inside initial terminal time initialPositive terminalPositive
      ⟨lower, upper⟩
    have same := congrArg (fun matrix : Matrix2 Rational => Parameter.value matrix time) matrixOriginal
    exact ⟨actual.1.trans_eq same.symm, same.trans_le actual.2⟩
  let map := fun time => first + (last - first) * Parameter.value actualMatrix time
  let tangent := fun time => (last - first) * Parameter.derivative actualMatrix time
  have inside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : 0 ≤ map time ∧ map time ≤ 1 := by
    have actual := coordinate_between initialInside terminalInside (imageInside time lower upper)
    exact ⟨actual.1.trans_eq (by dsimp only [map]; ring1),
      (show map time = first + Parameter.value actualMatrix time * (last - first) by
        dsimp only [map]; ring1).trans_le actual.2⟩
  have tangentNonnegative : 0 ≤ tangentBound :=
    (Order.Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct actualMatrix.determinant)
      (Arithmetic.pow_nonneg_direct floorPositive.le 4)).trans_eq tangentOriginal.symm
  have remainderNonnegative : 0 ≤ remainderBound :=
    (Order.Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct (actualMatrix.determinant * actualMatrix.c))
      (Arithmetic.pow_nonneg_direct floorPositive.le 6)).trans_eq remainderOriginal.symm
  have actual := RefinementProgram.Admits.reparameterization_cell_sample_le admitted map tangent inside
    ((last - first) ^ 2 * tangentBound) ((last - first) ^ 2 * tangentBound)
    ((last - first) ^ 2 * remainderBound)
    (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) tangentNonnegative)
    (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) remainderNonnegative)
    (by
      intro time lower upper
      have bound := (Parameter.derivative_square_le actualMatrix time floor floorPositive
        (floorAt time lower upper)).trans_eq tangentOriginal.symm
      exact (show tangent time ^ 2 = (last - first) ^ 2 * Parameter.derivative actualMatrix time ^ 2 by
        dsimp only [tangent]; ring1).trans_le
          (Arithmetic.mul_le_mul_of_nonneg_left_direct bound (Arithmetic.sq_nonneg_direct _)))
    (by
      intro x y xLower xUpper yLower yUpper
      have bound := (Parameter.displacement_square_le actualMatrix x y floor floorPositive
        (floorAt x xLower xUpper) (floorAt y yLower yUpper)).trans_eq
          (congrArg (fun bound : Rational => bound * (x - y) ^ 2) tangentOriginal.symm)
      exact (show (map x - map y) ^ 2 = (last - first) ^ 2 *
        (Parameter.value actualMatrix x - Parameter.value actualMatrix y) ^ 2 by dsimp only [map]; ring1).trans_le
        ((Arithmetic.mul_le_mul_of_nonneg_left_direct bound (Arithmetic.sq_nonneg_direct _)).trans_eq (by ring1)))
    (by
      intro x y xLower xUpper yLower yUpper
      have bound := (Parameter.remainder_square_le actualMatrix x y floor floorPositive
        (floorAt x xLower xUpper) (floorAt y yLower yUpper)).trans_eq
          (congrArg (fun bound : Rational => bound * (x - y) ^ 4) remainderOriginal.symm)
      exact (show (map x - map y - tangent y * (x - y)) ^ 2 = (last - first) ^ 2 *
        (Parameter.value actualMatrix x - Parameter.value actualMatrix y -
          Parameter.derivative actualMatrix y * (x - y)) ^ 2 by dsimp only [map, tangent]; ring1).trans_le
        ((Arithmetic.mul_le_mul_of_nonneg_left_direct bound (Arithmetic.sq_nonneg_direct _)).trans_eq (by ring1)))
    (by
      intro time lower upper
      exact weighted_subsegment_coefficient_of_geometry a b weightedFirst weightedLast first last initial terminal
        whole part
        first_eq last_eq actualMatrix matrixOriginal parameterPositive time
        (floorPositive.trans_le (floorAt time lower upper)).ne'
        (wholeNonzero _ (inside time lower upper).1 (inside time lower upper).2)
        (pointOriginal time lower upper) (velocityOriginal time lower upper))
    stage cell singleton paid
  have endpoints := Parameter.endpointWeights_endpoints initial terminal initialPositive terminalPositive
  have firstImage : map 0 = first := by
    have point := (congrArg (fun matrix : Matrix2 Rational => Parameter.value matrix 0) matrixOriginal).trans
      endpoints.1
    dsimp only [map]
    rewrite [point]
    ring1
  have lastImage : map 1 = last := by
    have point := (congrArg (fun matrix : Matrix2 Rational => Parameter.value matrix 1) matrixOriginal).trans
      endpoints.2
    dsimp only [map]
    rewrite [point]
    ring1
  dsimp only at actual
  rewrite [firstImage, lastImage] at actual
  rewrite [primitiveOriginal]
  exact actual

/-- A genuinely weighted signed subsegment compares with the same retained original whole-cell primitive.

Both endpoint equations refer to the original segment's actual points. The
positive endpoint weights and supplied quotient matrix determine the true
parameter, derivative and finite remainder payments. The original source
cell, completed primitive and independently admitted weighted programme
remain supplied caches. No interval programme, head, scan or endpoint/source
comparison is selected or constructed by this estimate.
-/
public theorem weighted_subsegment_cell_sample_le {parameter : Rational}
    (a b weightedFirst weightedLast : Canonical) (first last initial terminal : Rational)
    (whole : Prepared (segment a b) 0 1) (part : Prepared (segment weightedFirst weightedLast) 0 1)
    (first_eq : weightedFirst = ⟨initial * ((segment a b).point first).re,
      initial * ((segment a b).point first).im⟩)
    (last_eq : weightedLast = ⟨terminal * ((segment a b).point last).re,
      terminal * ((segment a b).point last).im⟩)
    (initialInside : 0 ≤ first ∧ first ≤ 1) (terminalInside : 0 ≤ last ∧ last ≤ 1)
    (actualMatrix : Matrix2 Rational) (matrixOriginal : actualMatrix = Parameter.endpointWeights initial terminal)
    (parameterPositive : 0 < parameter) (initialPositive : 0 < initial) (terminalPositive : 0 < terminal)
    (floor tangentBound remainderBound : Rational) (floorOriginal : floor = min initial terminal)
    (tangentOriginal : tangentBound = actualMatrix.determinant ^ 2 / floor ^ 4)
    (remainderOriginal : remainderBound = (actualMatrix.determinant * actualMatrix.c) ^ 2 / floor ^ 6)
    (wholeProgram target : RefinementProgram) (admitted : target.Admits (part.turningCoefficient parameter))
    (wholeNonzero : ∀ time, 0 ≤ time → time ≤ 1 → whole.position parameter time ≠ 0)
    (stage : Nat) (cell : CellModel) (singleton : (wholeProgram.model stage).cells = [cell])
    (paid : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (cell.displacement * Evaluation.eval cell.polynomial ⟨time, 0⟩ -
        whole.turningCoefficient parameter time) ≤ cell.weightedAllowance)
    (primitive : DensePrimitive (Primitive.displacedPolynomial cell) Primitive.unitBox)
    (primitiveOriginal : primitive =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox) :
    Norm.Basic.normSq (primitive.value.eval (⟨last, 0⟩ : Canonical) -
      primitive.value.eval (⟨first, 0⟩ : Canonical) - (target.model stage).integralSample) ≤
      quarterRadius (4 * ((last - first) ^ 2 * tangentBound * wholeProgram.errorScale + target.errorScale)) stage := by
  apply weighted_subsegment_cell_sample_le_of_geometry a b weightedFirst weightedLast first last initial terminal
    whole part first_eq last_eq initialInside terminalInside actualMatrix matrixOriginal parameterPositive
    initialPositive terminalPositive floor tangentBound remainderBound floorOriginal tangentOriginal remainderOriginal
    wholeProgram target admitted ?_ ?_ wholeNonzero stage cell singleton paid primitive primitiveOriginal
  · intro time _ _
    dsimp only [Prepared.position]
    rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1, segment_point]
    rfl
  · intro time _ _
    dsimp only [Prepared.tangent, Pair.scale]
    rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1, segment_tangent]
    apply Pair.ext <;> dsimp only [Basic.sub_re, Basic.sub_im] <;> ring1

end WeightedSubsegment

end Purelib.RationalFunctions.Curve.Canonical.Line
