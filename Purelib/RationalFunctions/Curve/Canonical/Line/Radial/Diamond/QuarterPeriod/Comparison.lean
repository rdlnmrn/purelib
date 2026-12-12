module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Integration.Polynomial.Gaussian.Cell.Bounds
import Purelib.Integration.Polynomial.Gaussian.Cell.Constant
import Purelib.Integration.Polynomial.Gaussian.Cell.Restriction
import Purelib.Integration.Program.Comparison
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Program.Gaussian.Name
import Purelib.Tactic.Ring
import Purelib.Approximation.Matrix.Operational.Named

open Purelib.Data.Rat.Geometric
/-! # The retained dyadic observation and the original diamond quarter program -/

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod

open Purelib
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison (add_agreesWith geometricExact_equivalent_exact)
open Purelib.Approximation.Rational
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval.Bisection
open Bounds.Abs
open Quadrature (densityKernel_time_secant densityTimeSlope densityTimeSlope_nonnegative)
open Purelib.Integration
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

local notation "real" => Cast.CoordinateTaylor.ofCoordinate

/-- Embed a rational square as the actual Gaussian squared norm on the real axis. -/
private theorem real_normSq (value : Rational) : Norm.Basic.normSq (real value) = value ^ 2 :=
  (Norm.Basic.normSq_eq_canonical _).trans (Cast.ofCoordinate_normSq value)

/-- The weighted reading of a concatenation retains the exact sum of the original two readings. -/
private theorem tagged_append (left right : List Cell) (read : Rational → Rational) :
    Cell.taggedReading (left ++ right) read = Cell.taggedReading left read + Cell.taggedReading right read := by
  unfold Cell.taggedReading
  rw [Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc]

/-- Compare one restricted original polynomial with the original constant integrand at its tag. -/
private theorem leaf_error (model : CellModel) (cell : Cell) (read : Rational → Rational) (budget : Rational)
    (close : ∀ fraction : Rational, 0 ≤ fraction → fraction ≤ 1 →
      Norm.Basic.normSq (model.displacement * Evaluation.eval model.polynomial
        (real (cell.start + cell.signedLength * fraction)) - real (read cell.start)) ≤ budget) :
    Norm.Basic.normSq ((model.restrictParameter cell.start cell.finish).integralSample -
      real (cell.signedLength * read cell.start)) ≤ 2 * (cell.signedLength ^ 2 * budget) := by
  let constant := CellModel.exact (real cell.start) (real cell.finish) (Basic.constant (real (read cell.start)))
  have displacement : constant.displacement = real cell.signedLength := by
    change real cell.finish - real cell.start = real (cell.finish - cell.start)
    exact (Cast.ofCoordinate_sub _ _).symm
  have constantValue : constant.integralSample = real (cell.signedLength * read cell.start) := by
    rw [constant.integralSample_constant _ rfl, displacement, ← Cast.ofCoordinate_mul]
  have bound := CellModel.integralSample_signed_normSq_le (model.restrictParameter cell.start cell.finish)
    constant 1 (by decide +kernel) (cell.signedLength ^ 2 * budget) (by
      intro fraction lower upper
      have restricted := model.restrictParameterWith_coefficient cell.start cell.finish
        (Restriction.Basic.restrict model.polynomial ⟨cell.start, 0⟩ ⟨cell.finish, 0⟩) rfl fraction
      change (model.restrictParameter cell.start cell.finish).displacement *
        Evaluation.eval (model.restrictParameter cell.start cell.finish).polynomial (real fraction) =
          (model.displacement * Evaluation.eval model.polynomial (real (cell.start + cell.signedLength * fraction))) *
            real cell.signedLength at restricted
      change Norm.Basic.normSq
        ((model.restrictParameter cell.start cell.finish).displacement *
          Evaluation.eval (model.restrictParameter cell.start cell.finish).polynomial (real fraction) -
          1 * (constant.displacement * Evaluation.eval constant.polynomial (real fraction))) ≤ _
      have constantPolynomial : constant.polynomial = Basic.constant (real (read cell.start)) := (rfl)
      rw [restricted, Data.Gaussian.Basic.one_mul, displacement, constantPolynomial, Evaluation.eval_constant]
      rw [show
        (model.displacement * Evaluation.eval model.polynomial (real (cell.start + cell.signedLength * fraction))) *
          real cell.signedLength - real cell.signedLength * real (read cell.start) =
        real cell.signedLength * (model.displacement * Evaluation.eval model.polynomial
          (real (cell.start + cell.signedLength * fraction)) - real (read cell.start)) by ring1,
        Norm.Basic.normSq_mul, real_normSq]
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct (close fraction lower upper)
        (Arithmetic.sq_nonneg_direct _))
  rw [Data.Gaussian.Basic.one_mul, constantValue] at bound
  exact bound

/-- The two genuine equal-width halves combine the same leaf-wise source bound without loss of scale. -/
private theorem dyadic_error (model : CellModel) (read : Rational → Rational) (budget : Rational)
    (domain : Interval.Bounds) (depth : Nat)
    (close : ∀ cell ∈ Cell.dyadic domain depth, ∀ fraction : Rational, 0 ≤ fraction → fraction ≤ 1 →
      Norm.Basic.normSq (model.displacement * Evaluation.eval model.polynomial
        (real (cell.start + cell.signedLength * fraction)) - real (read cell.start)) ≤ budget) :
    Norm.Basic.normSq ((model.restrictParameter domain.lower domain.upper).integralSample -
      real (Cell.taggedReading (Cell.dyadic domain depth) read)) ≤ 2 * (domain.width ^ 2 * budget) := by
  induction depth generalizing domain with
  | zero =>
      let cell : Cell := ⟨domain.lower, domain.upper⟩
      have belongs : cell ∈ Cell.dyadic domain 0 := List.mem_cons_self
      have original := leaf_error model cell read budget (close cell belongs)
      change Norm.Basic.normSq ((model.restrictParameter domain.lower domain.upper).integralSample -
        real (cell.signedLength * read cell.start + 0)) ≤ _
      rw [show cell.signedLength * read cell.start + 0 = cell.signedLength * read cell.start by ring1]
      exact original
  | succ depth ih =>
      rw [Cell.dyadic_split, tagged_append, Cast.ofCoordinate_add]
      let first := leftHalf domain
      let last := rightHalf domain
      have partition := Cell.dyadic_split domain depth
      have left := ih first (fun cell member => close cell (by
        rw [partition]
        exact Membership.mem_append.mpr (Or.inl member)))
      have right := ih last (fun cell member => close cell (by
        rw [partition]
        exact Membership.mem_append.mpr (Or.inr member)))
      rw [model.restrictParameter_sample_concat domain.lower (midpoint domain) domain.upper]
      let firstError := (model.restrictParameter first.lower first.upper).integralSample -
        real (Cell.taggedReading (Cell.dyadic first depth) read)
      let lastError := (model.restrictParameter last.lower last.upper).integralSample -
        real (Cell.taggedReading (Cell.dyadic last depth) read)
      have reassociate :
          (model.restrictParameter domain.lower (midpoint domain)).integralSample +
            (model.restrictParameter (midpoint domain) domain.upper).integralSample -
              (real (Cell.taggedReading (Cell.dyadic first depth) read) +
                real (Cell.taggedReading (Cell.dyadic last depth) read)) =
            firstError + lastError := by
        change (model.restrictParameter first.lower first.upper).integralSample +
          (model.restrictParameter last.lower last.upper).integralSample - _ = _
        unfold firstError lastError
        ring1
      rw [reassociate]
      have firstWidth := leftHalf_width domain
      have lastWidth := rightHalf_width domain
      change Norm.Basic.normSq firstError ≤ 2 * ((leftHalf domain).width ^ 2 * budget) at left
      change Norm.Basic.normSq lastError ≤ 2 * ((rightHalf domain).width ^ 2 * budget) at right
      rw [firstWidth] at left
      rw [lastWidth] at right
      exact (Norm.Bounds.normSq_add_le_two _ _).trans
        ((Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct left right)
          (by decide +kernel)).trans_eq (by
            rw [Fraction.Field.div_eq_mul_inv_direct]
            rw [show (2 : Rational)⁻¹ = 1 / 2 by decide +kernel]
            have half : (1 / 2 : Rational) * (1 / 2) = 1 / 4 := by decide +kernel
            rw [Fraction.Field.mul_pow_direct, pow_two (1 / 2 : Rational), half]
            have combine : (2 : Rational) * (2 * (1 / 4) + 2 * (1 / 4)) = 2 := by decide +kernel
            calc
              _ = 2 * (2 * (1 / 4) + 2 * (1 / 4)) * (domain.width ^ 2 * budget) := by ring1
              _ = _ := by rw [combine]))

/-- Scaling a retained density kernel by the original inverse parameter recovers the same quarter kernel. -/
private theorem unweight_kernel {parameter : Rational} (positive : 0 < parameter) (time : Rational) :
    parameter⁻¹ * densityKernel parameter time = kernel parameter time := by
  unfold densityKernel
  rw [← Fraction.Field.mul_assoc, Fraction.Field.inv_mul_cancel _ positive.ne', Fraction.Field.one_mul]

/-- The original quarter kernel varies with the scalar modulus of its weighted kernel. -/
private theorem kernel_time_error {parameter first last : Rational} (positive : 0 < parameter)
    (firstInside : span.Contains first) (lastInside : span.Contains last) :
    Fraction.abs (kernel parameter first - kernel parameter last) ≤
      (parameter⁻¹ * densityTimeSlope (min 1 parameter) parameter) * Fraction.abs (first - last) := by
  have floor : 0 < min 1 parameter := Basic.lt_min (by decide +kernel) positive
  have paid := densityKernel_time_secant floor (Basic.min_le_left _ _) (Basic.min_le_right _ _)
    (Basic.le_refl parameter) firstInside lastInside
  have inverse := Field.inv_pos_direct positive
  rw [← unweight_kernel positive first, ← unweight_kernel positive last]
  rw [show parameter⁻¹ * densityKernel parameter first - parameter⁻¹ * densityKernel parameter last =
    parameter⁻¹ * (densityKernel parameter first - densityKernel parameter last) by ring1,
    abs_mul_direct, abs_of_nonnegative inverse.le]
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct paid inverse.le).trans_eq (by ring1)

/-- The actual affine parameter stays in the same dyadic leaf within its exact weight of the original tag. -/
private theorem leaf_coordinate {cell : Cell} (ordered : cell.start ≤ cell.finish)
    {fraction : Rational} (low : 0 ≤ fraction) (high : fraction ≤ 1) :
    let parameter := cell.start + cell.signedLength * fraction
    cell.start ≤ parameter ∧ parameter ≤ cell.finish ∧
      Fraction.abs (parameter - cell.start) ≤ cell.signedLength := by
  let width := cell.signedLength
  have nonnegative : 0 ≤ width := Arithmetic.sub_nonneg_direct ordered
  have displacement := Arithmetic.mul_nonneg_direct nonnegative low
  have left : cell.start ≤ cell.start + width * fraction :=
    (show cell.start = cell.start + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) displacement)
  have right : cell.start + width * fraction ≤ cell.finish :=
    (Arithmetic.add_le_add_direct (Basic.le_refl _)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct high nonnegative)).trans_eq (by
        change cell.start + (cell.finish - cell.start) * 1 = _
        ring1)
  refine ⟨left, right, ?_⟩
  rw [abs_of_nonnegative (Arithmetic.sub_nonneg_direct left)]
  exact (Arithmetic.sub_le_sub_right_direct right cell.start)

/-- A lifted continuous coefficient admission pays the original dyadic tagged reading of the same coefficient. -/
private theorem local_admitted (model : CellModel) {parameter : Rational} (positive : 0 < parameter)
    (error : Rational)
    (admitted : ∀ t : Rational, 0 ≤ t → t ≤ 1 →
      Norm.Basic.normSq (model.displacement * Evaluation.eval model.polynomial (real t) -
        real (kernel parameter t)) ≤ error)
    (depth : Nat) :
    Norm.Basic.normSq (model.integralSample - real ((Quadrature.build depth).read parameter)) ≤
      4 * (error + ((parameter⁻¹ * densityTimeSlope (min 1 parameter) parameter) *
        (1 / 2 : Rational) ^ depth) ^ 2) := by
  let slope := parameter⁻¹ * densityTimeSlope (min 1 parameter) parameter
  let errorAtTag := (slope * (1 / 2 : Rational) ^ depth) ^ 2
  let budget := 2 * (error + errorAtTag)
  have slopeNonnegative : 0 ≤ slope := Arithmetic.mul_nonneg_direct
    (Field.inv_pos_direct positive).le (densityTimeSlope_nonnegative positive.le)
  have localBound : ∀ cell ∈ Cell.dyadic span depth, ∀ fraction : Rational, 0 ≤ fraction → fraction ≤ 1 →
      Norm.Basic.normSq (model.displacement * Evaluation.eval model.polynomial
        (real (cell.start + cell.signedLength * fraction)) - real (kernel parameter cell.start)) ≤ budget := by
    intro cell member fraction low high
    let time := cell.start + cell.signedLength * fraction
    let polynomialValue := model.displacement * Evaluation.eval model.polynomial (real time)
    let atTime := real (kernel parameter time)
    let atTag := real (kernel parameter cell.start)
    have ends := Cell.dyadic_contained span depth member
    have dev := leaf_coordinate (Cell.dyadic_ordered span depth cell member) low high
    have timeInside : span.Contains time := ⟨ends.1.1.trans dev.1, dev.2.1.trans ends.2.2⟩
    have width : cell.signedLength = (1 / 2 : Rational) ^ depth := by
      rw [Cell.dyadic_signedLength span depth member]
      change 1 * (1 / 2 : Rational) ^ depth = _
      rw [Fraction.Field.one_mul]
    have movement := dev.2.2
    change Fraction.abs (time - cell.start) ≤ cell.signedLength at movement
    rw [width] at movement
    have timeDifference := (kernel_time_error positive timeInside ends.1).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct movement slopeNonnegative)
    have square := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) timeDifference 2
    rw [abs_sq_direct] at square
    have variation : Norm.Basic.normSq (atTime - atTag) ≤ errorAtTag := by
      unfold atTime atTag
      rw [← Cast.ofCoordinate_sub, real_normSq]
      exact square
    have approximation : Norm.Basic.normSq (polynomialValue - atTime) ≤ error :=
      admitted time timeInside.1 timeInside.2
    change Norm.Basic.normSq (polynomialValue - atTag) ≤ budget
    rw [show polynomialValue - atTag = (polynomialValue - atTime) + (atTime - atTag) by ring1]
    exact (Norm.Bounds.normSq_add_le_two _ _).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct approximation variation)
        (by decide +kernel))
  have comparison := dyadic_error model (kernel parameter) budget span depth localBound
  change Norm.Basic.normSq ((model.restrictParameter 0 1).integralSample -
    real (Cell.taggedReading (Cell.dyadic span depth) (kernel parameter))) ≤ 2 * (1 ^ 2 * budget) at comparison
  have original : (model.restrictParameter 0 1).integralSample = model.integralSample := by
    rw [model.restrictParameter_integralSample]
    rfl
  rw [original] at comparison
  rw [Quadrature.read, (Quadrature.build depth).cells_eq, Quadrature.build_depth]
  exact comparison.trans_eq (by unfold budget errorAtTag slope; ring1)

/-- Compare the admitted program's original sample with the actual quadrature at that same displayed stage. -/
private theorem admitted_sample_close (program : RefinementProgram) {parameter : Rational}
    (positive : 0 < parameter)
    (admission : program.Admits (fun t => real (kernel parameter t))) (stage : Nat) :
    Norm.Basic.normSq (program.geometric.sample stage -
      (Quadrature.observation parameter positive).sample stage) ≤
      quarterRadius (4 * (program.errorScale +
        (parameter⁻¹ * densityTimeSlope (min 1 parameter) parameter) ^ 2)) stage := by
  obtain ⟨model, model_eq, admitted⟩ := admission stage
  have allowance := program.modelAllowance_le stage
  change (PathModel.mk (program.model stage).cells).aggregateAllowance ≤ _ at allowance
  rw [model_eq, PathModel.singleton_aggregateAllowance] at allowance
  have compared := local_admitted model positive (quarterRadius program.errorScale stage)
    (fun t low high => (admitted t low high).trans allowance) stage
  rw [RefinementProgram.geometric_sample, Quadrature.observation_sample]
  have sampleReadback : (program.model stage).integralSample = model.integralSample := by
    change (PathModel.mk (program.model stage).cells).integralSample = _
    rw [model_eq]
    change model.integralSample + (0 : Canonical) = _
    rw [Data.Gaussian.Basic.add_zero]
  rw [sampleReadback]
  refine compared.trans_eq ?_
  let slope := parameter⁻¹ * densityTimeSlope (min 1 parameter) parameter
  have powerSquare : ((1 / 2 : Rational) ^ stage) ^ 2 = (1 / 4 : Rational) ^ stage := by
    calc
      _ = (1 / 2 : Rational) ^ stage * (1 / 2 : Rational) ^ stage := by ring1
      _ = ((1 / 2 : Rational) * (1 / 2 : Rational)) ^ stage :=
        (Fraction.Field.mul_pow_direct _ _ stage).symm
      _ = _ := congrArg (fun value : Rational => value ^ stage) (by decide +kernel)
  change 4 * (quarterRadius program.errorScale stage + (slope * (1 / 2 : Rational) ^ stage) ^ 2) =
    quarterRadius (4 * (program.errorScale + slope ^ 2)) stage
  rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, Fraction.Field.mul_pow_direct, powerSquare]
  ring1

/-- Compare the exact original admitted output with the rational observation from its same coefficient. -/
private def admitted_equivalent (program : RefinementProgram) {parameter : Rational} (positive : 0 < parameter)
    (admitted : program.Admits (fun t => real (kernel parameter t))) :
    NamedEquivalent program.output.name
      (geometricNamed (Quadrature.observation parameter positive)).name := by
  let scale := 4 * (program.errorScale + (parameter⁻¹ * densityTimeSlope (min 1 parameter) parameter) ^ 2)
  have sumNonnegative : 0 ≤ program.errorScale + (parameter⁻¹ * densityTimeSlope (min 1 parameter) parameter) ^ 2 :=
    (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct program.errorScale_nonneg (Arithmetic.sq_nonneg_direct _))
  have scaleNonnegative : 0 ≤ scale :=
    Arithmetic.mul_nonneg_direct (by decide +kernel) sumNonnegative
  exact (Program.Comparison.output_equivalent_geometric program).trans
    (Program.Comparison.geometricNamed_equivalent_of_samples_close _ _ scale scaleNonnegative
      (admitted_sample_close program positive admitted))

/-- The original canonical positive-quarter program names the same retained rational quadrature.

The supplied source keeps its original preparation and existing admitted
Gaussian program. Restriction compares that program's actual coefficients
with the same canonical coefficient read at each original dyadic tag. -/
public def source_quarter_equivalent {parameter : Rational} (source : Source parameter) :
    NamedEquivalent (source.programs 0).output.name
      (geometricNamed (Quadrature.observation parameter source.positive)).name := by
  let program := source.programs 0
  have endpoint : source.curves 0 = diamondSide 0 := source.curves_eq 0
  let original := source.preparations.get 0
  have coefficient (time : Rational) :
      original.turningCoefficient parameter time = real (kernel parameter time) := by
    have same : original.turningCoefficient parameter time =
        (original.cast endpoint).turningCoefficient parameter time :=
      by
        unfold Prepared.turningCoefficient
        dsimp only
        rw [Prepared.cast_position, Prepared.cast_tangent]
    exact same.trans (turningCoefficient_eq (original.cast endpoint) parameter time)
  have sourceAdmitted : program.Admits (fun t => real (kernel parameter t)) :=
    (source.admitted 0).congr (fun time _ _ => coefficient time)
  exact admitted_equivalent program source.positive sourceAdmitted

/-- Every original Euclidean source quarter admits the kernel used at the rational tags. -/
private theorem unit_admission (source : Source 1) (index : Geometry.Plane.Quadrant) :
    (source.programs index).Admits (fun t => real (kernel 1 t)) :=
  (source.unit_admitted index).congr (fun time _ _ => by
    apply congrArg real
    unfold kernel norm
    rw [Fraction.Field.one_mul, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul])

/-- Every actual Euclidean diamond quarter names the same rational quarter observation. -/
public def source_unit_quarter_equivalent (source : Source 1) (index : Geometry.Plane.Quadrant) :
    NamedEquivalent (source.programs index).output.name
      (geometricNamed (Quadrature.observation 1 source.positive)).name := by
  exact admitted_equivalent _ source.positive (unit_admission source index)

/-- Scale a quarter's observation at its exact original sample index. -/
private def scaledObservation (factor : Rational) (observation : GeometricApproximation) :
    GeometricApproximation :=
  (GeometricApproximation.exact (real factor)).mul observation

/-- The scale consumes only one original sample at the supplied index. -/
private theorem scaledObservation_sample (factor : Rational) (observation : GeometricApproximation) (stage : Nat) :
    (scaledObservation factor observation).sample stage = real factor * observation.sample stage := by
  rw [scaledObservation, GeometricApproximation.mul_sample, GeometricApproximation.exact_sample]

/-- Adding one original quarter gives the next scalar multiple of the same observation. -/
private theorem scaledObservation_succ (factor : Rational) (observation : GeometricApproximation) (stage : Nat) :
    (scaledObservation (factor + 1) observation).sample stage =
      observation.sample stage + (scaledObservation factor observation).sample stage := by
  rw [scaledObservation_sample, scaledObservation_sample, Cast.ofCoordinate_add]
  change (real factor + 1) * observation.sample stage = _
  ring1

/-- The actual ordered Euclidean diamond period equals four copies of the rational quarter observation.

The comparison consumes all four original admitted programs and retains
their order. The target reads its quarter once and scales that same
sample by four. -/
public def source_unit_period_equivalent (source : Source 1) :
    NamedEquivalent (RefinementProgram.outputSum source.word).name
      (geometricNamed
        ((GeometricApproximation.exact (real 4)).mul (Quadrature.observation 1 source.positive))).name := by
  let quarter := Quadrature.observation 1 source.positive
  let double := scaledObservation 2 quarter
  let triple := scaledObservation 3 quarter
  let full := scaledObservation 4 quarter
  let one := RefinementProgram.outputSum [source.programs 3]
  let two := RefinementProgram.outputSum [source.programs 2, source.programs 3]
  let three := RefinementProgram.outputSum [source.programs 1, source.programs 2, source.programs 3]
  have last : NamedEquivalent one.name (geometricNamed quarter).name :=
    add_agreesWith (source.programs 3).output (RefinementProgram.outputSum []) quarter
      (GeometricApproximation.exact 0) quarter (source_unit_quarter_equivalent source 3)
      (geometricExact_equivalent_exact 0).symm (by
        intro index
        rw [GeometricApproximation.exact_sample, Data.Gaussian.Basic.add_zero])
  have next : NamedEquivalent two.name (geometricNamed double).name :=
    add_agreesWith (source.programs 2).output one quarter quarter double
      (source_unit_quarter_equivalent source 2) last (by
        intro index
        rw [show double = scaledObservation (1 + 1) quarter from
          congrArg (fun factor => scaledObservation factor quarter) (by decide +kernel),
          scaledObservation_succ, scaledObservation_sample]
        change quarter.sample index + 1 * quarter.sample index = _
        rw [Data.Gaussian.Basic.one_mul])
  have following : NamedEquivalent three.name (geometricNamed triple).name :=
    add_agreesWith (source.programs 1).output two quarter double triple
      (source_unit_quarter_equivalent source 1) next (by
        intro index
        rw [show triple = scaledObservation (2 + 1) quarter from
          congrArg (fun factor => scaledObservation factor quarter) (by decide +kernel),
          scaledObservation_succ])
  exact add_agreesWith (source.programs 0).output three quarter triple full
    (source_unit_quarter_equivalent source 0) following (by
      intro index
      rw [show full = scaledObservation (3 + 1) quarter from
        congrArg (fun factor => scaledObservation factor quarter) (by decide +kernel),
        scaledObservation_succ])

/-- The Euclidean coefficient of the actual two-grid quarter comparison. -/
private def euclideanSlope : Rational := densityTimeSlope 1 1

/-- The Euclidean time slope is nonnegative. -/
private theorem euclideanSlope_nonnegative : 0 ≤ euclideanSlope :=
  densityTimeSlope_nonnegative (by decide +kernel)

/-- The squared admission and tag errors give a root-free linear allowance at one source quarter. -/
private def unitQuarterScale (program : RefinementProgram) : Rational := 1 + program.errorScale + 2 * euclideanSlope

/-- All original source quarter allowances are nonnegative. -/
private theorem unitQuarterScale_nonnegative (program : RefinementProgram) : 0 ≤ unitQuarterScale program := by
  unfold unitQuarterScale
  have first := Arithmetic.add_le_add_direct (by decide +kernel : (0 : Rational) ≤ 1) program.errorScale_nonneg
  have last := Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) euclideanSlope_nonnegative
  exact Arithmetic.add_le_add_direct first last

/-- The linear allowance pays the original quarter's squared admission and quadrature discrepancy. -/
private theorem unitQuarterScale_sq (program : RefinementProgram) :
    4 * (program.errorScale + euclideanSlope ^ 2) ≤ unitQuarterScale program ^ 2 := by
  apply Arithmetic.le_of_sub_nonneg_direct
  have first := Arithmetic.sq_nonneg_direct (program.errorScale - 1)
  have tail := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 4) euclideanSlope_nonnegative)
    ((show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct (by decide +kernel : (0 : Rational) ≤ 1) program.errorScale_nonneg))
  exact (Arithmetic.add_le_add_direct first tail).trans_eq (by unfold unitQuarterScale; ring1)

/-- Squaring a dyadic mesh width gives the corresponding quarter power. -/
private theorem half_pow_sq (stage : Nat) : ((1 / 2 : Rational) ^ stage) ^ 2 = (1 / 4 : Rational) ^ stage := by
  calc
    _ = (1 / 2 : Rational) ^ stage * (1 / 2 : Rational) ^ stage := by ring1
    _ = ((1 / 2 : Rational) * (1 / 2 : Rational)) ^ stage := (Fraction.Field.mul_pow_direct _ _ stage).symm
    _ = _ := congrArg (fun value : Rational => value ^ stage) (by decide +kernel)

/-- The original Euclidean quarter and its current grid have an explicit absolute discrepancy. -/
private theorem unit_quarter_sample_error (source : Source 1) (index : Geometry.Plane.Quadrant) (stage : Nat) :
    Fraction.abs (((source.programs index).geometric.sample stage).re - (Quadrature.build stage).read 1) ≤
      unitQuarterScale (source.programs index) * (1 / 2 : Rational) ^ stage := by
  let original := (source.programs index).geometric.sample stage
  let grid := Quadrature.build stage
  let tag := real (grid.read 1)
  let step := (1 / 2 : Rational) ^ stage
  let energy := (source.programs index).errorScale + euclideanSlope ^ 2
  have compared := admitted_sample_close (source.programs index) source.positive (unit_admission source index) stage
  rw [Quadrature.observation_sample, quarterRadius_eq_mul_pow, ← half_pow_sq] at compared
  have slope : (1 : Rational)⁻¹ * densityTimeSlope (min 1 1) 1 = euclideanSlope := by
    rw [Basic.min_eq_left (Basic.le_refl _), show (1 : Rational)⁻¹ = 1 by decide +kernel, Fraction.Field.one_mul]
    rfl
  rw [slope] at compared
  change Norm.Basic.normSq (original - tag) ≤ 4 * energy * step ^ 2 at compared
  have projection : (original.re - grid.read 1) ^ 2 ≤ Norm.Basic.normSq (original - tag) := by
    rw [Norm.Basic.normSq_eq_canonical]
    change (original.re - grid.read 1) ^ 2 ≤
      (original.re - grid.read 1) * (original.re - grid.read 1) + (original.im - 0) * (original.im - 0)
    apply Arithmetic.le_of_sub_nonneg_direct
    exact (Arithmetic.sq_nonneg_direct (original.im - 0)).trans_eq (by ring1)
  have upper := Arithmetic.mul_le_mul_of_nonneg_right_direct (unitQuarterScale_sq (source.programs index))
    (Arithmetic.sq_nonneg_direct step)
  have stepNonnegative : 0 ≤ step := Arithmetic.pow_nonneg_direct (by decide +kernel) stage
  apply Arithmetic.le_of_sq_le_sq_direct
    (Arithmetic.mul_nonneg_direct (unitQuarterScale_nonnegative (source.programs index)) stepNonnegative)
  rw [abs_sq_direct]
  exact (projection.trans (compared.trans upper)).trans_eq (by
    rw [Fraction.Field.mul_pow_direct])

/-- One scale pays the original four Euclidean quarters and an independent period grid. -/
public def unitPeriodSampleScale (source : Source 1) : Rational :=
  unitQuarterScale (source.programs 0) + unitQuarterScale (source.programs 1) +
    unitQuarterScale (source.programs 2) + unitQuarterScale (source.programs 3) + 4 * euclideanSlope

/-- The scale consists of nonnegative allowances for the four actual source programs and the auxiliary grid. -/
public theorem unitPeriodSampleScale_nonnegative (source : Source 1) : 0 ≤ unitPeriodSampleScale source := by
  have first : 0 ≤ unitQuarterScale (source.programs 0) := unitQuarterScale_nonnegative (source.programs 0)
  have second : 0 ≤ unitQuarterScale (source.programs 1) := unitQuarterScale_nonnegative (source.programs 1)
  have third : 0 ≤ unitQuarterScale (source.programs 2) := unitQuarterScale_nonnegative (source.programs 2)
  have fourth : 0 ≤ unitQuarterScale (source.programs 3) := unitQuarterScale_nonnegative (source.programs 3)
  have grid : 0 ≤ 4 * euclideanSlope :=
    Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 4) euclideanSlope_nonnegative
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg first second) third) fourth) grid

/-- The separately retained Euclidean tag grids compare in the units of a full turn. -/
private theorem four_quarter_grid_error (first last : Quadrature) :
    Fraction.abs (4 * first.read 1 - 4 * last.read 1) ≤
      (4 * euclideanSlope) * ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth) := by
  have compared := first.density_depth_error (parameter := 1) (lower := 1) (upper := 1) last
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [Quadrature.density, Quadrature.density, Fraction.Field.one_mul, Fraction.Field.one_mul] at compared
  rw [show 4 * first.read 1 - 4 * last.read 1 = 4 * (first.read 1 - last.read 1) by ring1,
    abs_mul_direct, abs_of_nonnegative (by decide +kernel : (0 : Rational) ≤ 4)]
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct compared (by decide +kernel)).trans_eq
    (by unfold euclideanSlope; ring1)

/-- Compare the actual legacy Euclidean period stage against the separately retained grid.

The displayed error uses the actual stage in the original four-quarter fold
and the actual depth in the auxiliary grid. Both observations keep their
own original data even when the stages differ. -/
public theorem unit_period_sample_error (source : Source 1) (grid : Quadrature) (stage : Nat) :
    Fraction.abs (((RefinementProgram.geometricSum source.word).sample stage).re - 4 * grid.read 1) ≤
      unitPeriodSampleScale source * ((1 / 2 : Rational) ^ stage + (1 / 2 : Rational) ^ grid.depth) := by
  let original := ((RefinementProgram.geometricSum source.word).sample stage).re
  let aligned := Quadrature.build stage
  let first (index : Geometry.Plane.Quadrant) := ((source.programs index).geometric.sample stage).re
  let delta (index : Geometry.Plane.Quadrant) := first index - aligned.read 1
  let scale (index : Geometry.Plane.Quadrant) := unitQuarterScale (source.programs index)
  let sourceScale := scale 0 + scale 1 + scale 2 + scale 3
  let step := (1 / 2 : Rational) ^ stage
  let gridStep := (1 / 2 : Rational) ^ grid.depth
  have originally : original = first 0 + (first 1 + (first 2 + (first 3 + 0))) := by
    unfold original
    rw [RefinementProgram.geometricSum_sample, Source.word]
    change (((source.programs 0).model stage).integralSample +
      (((source.programs 1).model stage).integralSample +
        (((source.programs 2).model stage).integralSample +
          (((source.programs 3).model stage).integralSample + 0)))).re = _
    unfold first
    rw [RefinementProgram.geometric_sample, RefinementProgram.geometric_sample,
      RefinementProgram.geometric_sample, RefinementProgram.geometric_sample]
    simp only [-eq_self, -iff_self, Data.Gaussian.Basic.add_re, Data.Gaussian.Basic.zero_re]
    rfl
  have split : original - 4 * aligned.read 1 = ((delta 0 + delta 1) + delta 2) + delta 3 := by
    rw [originally]
    unfold delta
    ring1
  have quarters : Fraction.abs (original - 4 * aligned.read 1) ≤ sourceScale * step := by
    have c0 := unit_quarter_sample_error source 0 stage
    have c1 := unit_quarter_sample_error source 1 stage
    have c2 := unit_quarter_sample_error source 2 stage
    have c3 := unit_quarter_sample_error source 3 stage
    have pair := (abs_add_le_direct (delta 0) (delta 1)).trans (Arithmetic.add_le_add_direct c0 c1)
    have triple := (abs_add_le_direct (delta 0 + delta 1) (delta 2)).trans (Arithmetic.add_le_add_direct pair c2)
    have all := (abs_add_le_direct ((delta 0 + delta 1) + delta 2) (delta 3)).trans
      (Arithmetic.add_le_add_direct triple c3)
    rw [split]
    exact all.trans_eq (by unfold sourceScale scale step; ring1)
  have grids := four_quarter_grid_error aligned grid
  have depthOriginal : aligned.depth = stage := Quadrature.build_depth stage
  rw [depthOriginal] at grids
  have gridStepNonnegative : 0 ≤ gridStep := Arithmetic.pow_nonneg_direct (by decide +kernel) grid.depth
  have sourceScaleNonnegative : 0 ≤ sourceScale := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct
      (unitQuarterScale_nonnegative _) (unitQuarterScale_nonnegative _)) (unitQuarterScale_nonnegative _))
    (unitQuarterScale_nonnegative _)
  have extra : 0 ≤ sourceScale * gridStep := Arithmetic.mul_nonneg_direct sourceScaleNonnegative gridStepNonnegative
  change Fraction.abs (original - 4 * grid.read 1) ≤ unitPeriodSampleScale source * (step + gridStep)
  rw [show original - 4 * grid.read 1 = (original - 4 * aligned.read 1) +
    (4 * aligned.read 1 - 4 * grid.read 1) by ring1]
  exact (abs_add_le_direct _ _).trans
    ((Arithmetic.add_le_add_direct quarters grids).trans
      ((show sourceScale * step + 4 * euclideanSlope * (step + gridStep) =
        (sourceScale * step + 4 * euclideanSlope * (step + gridStep)) + 0 by ring1).trans_le
        ((Arithmetic.add_le_add_direct (Basic.le_refl _) extra).trans_eq (by
          unfold unitPeriodSampleScale sourceScale scale
          ring1))))

/-- Select a common sufficient lower depth for the original legacy stage and retained period grid. -/
public def unitPeriodComparisonDepth (source : Source 1) (tolerance : Rational) : Nat :=
  2 * Search.firstQuarterBelow (2 * unitPeriodSampleScale source) 0 tolerance

/-- Independent retained stages above the selected lower depth pay the requested discrepancy. -/
public theorem unit_period_sample_paid (source : Source 1) (grid : Quadrature) (stage : Nat)
    {tolerance : Rational} (positive : 0 < tolerance)
    (legacyDepth : unitPeriodComparisonDepth source tolerance ≤ stage)
    (gridDepth : unitPeriodComparisonDepth source tolerance ≤ grid.depth) :
    Fraction.abs (((RefinementProgram.geometricSum source.word).sample stage).re - 4 * grid.read 1) ≤ tolerance := by
  let depth := unitPeriodComparisonDepth source tolerance
  let scale := unitPeriodSampleScale source
  have halfNonnegative : 0 ≤ (1 / 2 : Rational) := by decide +kernel
  have halfUnit : (1 / 2 : Rational) ≤ 1 := by decide +kernel
  have legacy := Depth.power_antitone halfNonnegative halfUnit legacyDepth
  have auxiliary := Depth.power_antitone halfNonnegative halfUnit gridDepth
  have sufficient : (1 / 2 : Rational) ^ depth * (2 * scale) ≤ tolerance := by
    unfold depth unitPeriodComparisonDepth
    rw [pow_mul, show (1 / 2 : Rational) ^ 2 = 1 / 4 by decide +kernel, Fraction.Field.mul_comm,
      ← quarterRadius_eq_mul_pow]
    exact (Search.firstQuarterBelow_accurate (2 * scale)
      (Arithmetic.mul_nonneg_direct (by decide +kernel) (unitPeriodSampleScale_nonnegative source))
      0 tolerance positive).le
  have summed := Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct legacy auxiliary)
    (unitPeriodSampleScale_nonnegative source)
  exact (unit_period_sample_error source grid stage).trans (summed.trans
    ((show unitPeriodSampleScale source * ((1 / 2 : Rational) ^ depth + (1 / 2 : Rational) ^ depth) =
      (1 / 2 : Rational) ^ depth * (2 * scale) by unfold scale; ring1).trans_le sufficient))

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod
