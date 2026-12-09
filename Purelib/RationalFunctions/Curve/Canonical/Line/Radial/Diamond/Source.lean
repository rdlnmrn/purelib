module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
public import Purelib.Data.Cached
import Purelib.Integration.Program.Gaussian.Rational.Order
public import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.Vector.Basic
public import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Ascending.Rational.Reciprocal
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.RationalFunctions.Ascending.Rational.Evaluation
import Purelib.Integration.Program.Gaussian.Rational
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Plane.Quadrant
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Ascending.Rational.Basic
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Data.Rat.Geometric.Contraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Retained positive-parameter diamond source banks

The original four side curves and supplied preparations remain retained.
Each actual rational expression, scaled numerator, residual and original
refinement program is cached, with one shared reciprocal and contraction
block. Positivity concerns these constructed prefix samples, not arbitrary
equivalent program presentations or an unproved winding/integral identity.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

open Purelib.Data (Cached)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Approximation.Gaussian

/-- Actual cache equations transport the geometric bounds to the same original supplied expression and scalar bounds. -/
theorem bounds_of_eq (parameter : Rational) (positive : 0 < parameter) (index : Quadrant)
    (curve : RationalCurve) (curve_eq : curve = diamondSide index) (prepared : Prepared curve 0 1)
    (actual : RationalPolynomial) (actual_eq : actual = expression parameter index)
    (floor ceiling : Rational) (floor_eq : floor = lower parameter) (ceiling_eq : ceiling = upper parameter) :
    RefinementProgram.RationalBounds actual floor ceiling 1 := by
  cases curve_eq
  cases actual_eq
  cases floor_eq
  cases ceiling_eq
  exact expression_bounds parameter positive index prepared

set_option genInjectivity false in
/-- Retained positivity, four original canonical diamond sides and their supplied preparations. -/
structure SourceGeometry (parameter : Rational) where
  /-- The retained original parameter is strictly positive. -/
  positive : 0 < parameter
  /-- The four original curve owners, in counterclockwise occurrence order. -/
  curves : VectorData RationalCurve 4
  /-- Each curve is its actual original canonical side. -/
  curves_eq : ∀ index, curves index = diamondSide index
  /-- The same original supplied curve/differential/cleared-edge caches. -/
  preparations : DependentVector (fun index => Prepared (curves index) 0 1)

constructive_injectivity SourceGeometry

set_option genInjectivity false in
/-- Shared whole-cell denominator floor, ceiling, reciprocal and contraction block for one positive parameter. -/
structure SourceSchedule (parameter : Rational) where
  /-- The original whole-cell denominator floor, cached once. -/
  floor : Cached (lower parameter)
  /-- The same whole-cell denominator ceiling, cached once. -/
  ceiling : Cached (upper parameter)
  /-- The shared original reciprocal ceiling. -/
  reciprocal : Cached ceiling.value⁻¹
  /-- The original shared finite contraction schedule. -/
  block : Cached (Contraction.block floor.value ceiling.value)

constructive_injectivity SourceSchedule

set_option genInjectivity false in
/-- Cached four-side rational expressions, scaled numerators, denominator residuals and refinement programs. -/
structure SourceTables where
  /-- The original constant-numerator/quadratic-denominator expressions. -/
  expressions : VectorData RationalPolynomial 4
  /-- The four actually scaled numerator tables. -/
  scaledNumerators : VectorData CoefficientPolynomial 4
  /-- The four actual denominator-residual tables. -/
  residuals : VectorData CoefficientPolynomial 4
  /-- The original refinement programs, retained once in actual side order. -/
  programs : VectorData RefinementProgram 4

constructive_injectivity SourceTables

set_option genInjectivity false in
/-- Pointwise defining equalities tying the four-side tables to the retained geometry and shared schedule. -/
structure SourceTableLaws (parameter : Rational) (geometry : SourceGeometry parameter)
    (schedule : SourceSchedule parameter) (tables : SourceTables) : Prop where
  /-- Each expression belongs to that same original side and parameter. -/
  expressions_eq : ∀ index, tables.expressions index = expression parameter index
  /-- Scaling uses the same retained shared reciprocal. -/
  scaled_eq : ∀ index,
    tables.scaledNumerators index = Basic.scale schedule.reciprocal.value (tables.expressions index).numerator
  /-- Each residual uses its original expression and the same shared reciprocal. -/
  residuals_eq : ∀ index,
    tables.residuals index = Reciprocal.residual (tables.expressions index).denominator schedule.reciprocal.value
  /-- Each program adopts these exact original scalar and polynomial caches. -/
  programs_eq : ∀ index,
    tables.programs index = RefinementProgram.ofRationalCaches (tables.expressions index)
      schedule.floor.value schedule.ceiling.value 1 schedule.reciprocal.value
      (bounds_of_eq parameter geometry.positive index (geometry.curves index) (geometry.curves_eq index)
        (geometry.preparations.get index) (tables.expressions index) (expressions_eq index)
        schedule.floor.value schedule.ceiling.value schedule.floor.eq schedule.ceiling.eq)
      schedule.reciprocal.eq (tables.scaledNumerators index) (tables.residuals index)
      (scaled_eq index) (residuals_eq index) schedule.block.value schedule.block.eq

set_option genInjectivity false in
/-- A four-side source retains original geometry and the exact finite rational-program construction caches.

The scalar parameter remains an index. Curve and preparation fields preserve
original nominal parents; every program equation uses the same expression,
scaled numerator, residual, reciprocal and block fields. No integral output,
period comparison, scanner result or desired sample floor is a field.
-/
structure Source (parameter : Rational) where
  /-- Retained parameter positivity, four canonical diamond side curves and their preparations. -/
  geometry : SourceGeometry parameter
  /-- Shared denominator floor, ceiling, reciprocal and contraction block caches. -/
  schedule : SourceSchedule parameter
  /-- Cached four-side expressions, scaled numerators, residuals and refinement programs. -/
  tables : SourceTables
  /-- Pointwise defining cache equations linking the four-side tables to geometry and schedule. -/
  tableLaws : SourceTableLaws parameter geometry schedule tables

constructive_injectivity Source

namespace Source

/-- The retained original parameter is strictly positive. -/
theorem positive {parameter : Rational} (source : Source parameter) : 0 < parameter :=
  source.geometry.positive

/-- The four original curve owners, in counterclockwise occurrence order. -/
abbrev curves {parameter : Rational} (source : Source parameter) : VectorData RationalCurve 4 :=
  source.geometry.curves

/-- Each curve is its actual original canonical side. -/
theorem curves_eq {parameter : Rational} (source : Source parameter) :
    ∀ index, source.curves index = diamondSide index :=
  source.geometry.curves_eq

/-- The same original supplied curve/differential/cleared-edge caches. -/
abbrev preparations {parameter : Rational} (source : Source parameter) :
    DependentVector (fun index => Prepared (source.curves index) 0 1) :=
  source.geometry.preparations

/-- The original whole-cell denominator floor, cached once. -/
abbrev floor {parameter : Rational} (source : Source parameter) : Rational :=
  source.schedule.floor.value

/-- The floor is computed in the same original parameter. -/
theorem floor_eq {parameter : Rational} (source : Source parameter) :
    source.floor = lower parameter :=
  source.schedule.floor.eq

/-- The same whole-cell denominator ceiling, cached once. -/
abbrev ceiling {parameter : Rational} (source : Source parameter) : Rational :=
  source.schedule.ceiling.value

/-- The ceiling retains the original parameter's units. -/
theorem ceiling_eq {parameter : Rational} (source : Source parameter) :
    source.ceiling = upper parameter :=
  source.schedule.ceiling.eq

/-- The shared original reciprocal ceiling. -/
abbrev reciprocal {parameter : Rational} (source : Source parameter) : Rational :=
  source.schedule.reciprocal.value

/-- The reciprocal belongs to that same actual cached ceiling. -/
theorem reciprocal_eq {parameter : Rational} (source : Source parameter) :
    source.reciprocal = source.ceiling⁻¹ :=
  source.schedule.reciprocal.eq

/-- The original constant-numerator/quadratic-denominator expressions. -/
abbrev expressions {parameter : Rational} (source : Source parameter) :
    VectorData RationalPolynomial 4 :=
  source.tables.expressions

/-- Each expression belongs to that same original side and parameter. -/
theorem expressions_eq {parameter : Rational} (source : Source parameter) :
    ∀ index, source.expressions index = expression parameter index :=
  source.tableLaws.expressions_eq

/-- The four actually scaled numerator tables. -/
abbrev scaledNumerators {parameter : Rational} (source : Source parameter) :
    VectorData CoefficientPolynomial 4 :=
  source.tables.scaledNumerators

/-- Scaling uses the same retained shared reciprocal. -/
theorem scaled_eq {parameter : Rational} (source : Source parameter) :
    ∀ index, source.scaledNumerators index =
      Basic.scale source.reciprocal (source.expressions index).numerator :=
  source.tableLaws.scaled_eq

/-- The four actual denominator-residual tables. -/
abbrev residuals {parameter : Rational} (source : Source parameter) :
    VectorData CoefficientPolynomial 4 :=
  source.tables.residuals

/-- Each residual uses its original expression and the same shared reciprocal. -/
theorem residuals_eq {parameter : Rational} (source : Source parameter) :
    ∀ index, source.residuals index =
      Reciprocal.residual (source.expressions index).denominator source.reciprocal :=
  source.tableLaws.residuals_eq

/-- The original shared finite contraction schedule. -/
abbrev block {parameter : Rational} (source : Source parameter) : Nat :=
  source.schedule.block.value

/-- The same cached floor and ceiling determine that schedule. -/
theorem block_eq {parameter : Rational} (source : Source parameter) :
    source.block = Contraction.block source.floor source.ceiling :=
  source.schedule.block.eq

/-- The original refinement programs, retained once in actual side order. -/
abbrev programs {parameter : Rational} (source : Source parameter) :
    VectorData RefinementProgram 4 :=
  source.tables.programs

/-- Each program adopts these exact original scalar and polynomial caches. -/
theorem programs_eq {parameter : Rational} (source : Source parameter) :
    ∀ index, source.programs index = RefinementProgram.ofRationalCaches
      (source.expressions index) source.floor source.ceiling 1 source.reciprocal
      (bounds_of_eq parameter source.positive index (source.curves index) (source.curves_eq index)
        (source.preparations.get index) (source.expressions index) (source.expressions_eq index)
        source.floor source.ceiling source.floor_eq source.ceiling_eq)
      source.reciprocal_eq (source.scaledNumerators index) (source.residuals index)
      (source.scaled_eq index) (source.residuals_eq index) source.block source.block_eq :=
  source.tableLaws.programs_eq

/-- Adopt the original geometry, expressions, polynomial tables and programs with their defining cache equations. -/
@[expose] def ofCaches := @Source.mk

/-- Compute each original scalar/table/program bank once while adopting the supplied original curves and preparations.

The reciprocal and contraction block are outside all entry factories.
Every constructed program adopts the same retained expression, numerator
and residual entry. Its actual cells remain the original deferred models.
-/
@[expose] def ofPrepared (parameter : Rational) (positive : 0 < parameter)
    (curves : VectorData RationalCurve 4) (curves_eq : ∀ index, curves index = diamondSide index)
    (preparations : DependentVector (fun index => Prepared (curves index) 0 1)) : Source parameter :=
  let floor := lower parameter
  let ceiling := upper parameter
  let reciprocal := ceiling⁻¹
  let expressions := vectorOfFn (expression parameter)
  let scaledAt (index : Quadrant) : CoefficientPolynomial :=
    Basic.scale reciprocal (expressions index).numerator
  let scaledNumerators := vectorOfFn scaledAt
  let residualAt (index : Quadrant) : CoefficientPolynomial :=
    Reciprocal.residual (expressions index).denominator reciprocal
  let residuals := vectorOfFn residualAt
  let block := Contraction.block floor ceiling
  let programAt (index : Quadrant) : RefinementProgram :=
    RefinementProgram.ofRationalCaches (expressions index) floor ceiling 1 reciprocal
      (bounds_of_eq parameter positive index (curves index) (curves_eq index) (preparations.get index)
        (expressions index) (vectorOfFn_apply (expression parameter) index) floor ceiling rfl rfl)
      rfl (scaledNumerators index) (residuals index)
      (vectorOfFn_apply scaledAt index) (vectorOfFn_apply residualAt index) block rfl
  let programs := vectorOfFn programAt
  Source.mk
    ⟨positive, curves, curves_eq, preparations⟩
    ⟨⟨floor, rfl⟩, ⟨ceiling, rfl⟩, ⟨reciprocal, rfl⟩, ⟨block, rfl⟩⟩
    ⟨expressions, scaledNumerators, residuals, programs⟩
    ⟨fun index => vectorOfFn_apply (expression parameter) index,
      fun index => vectorOfFn_apply scaledAt index,
      fun index => vectorOfFn_apply residualAt index,
      fun index => vectorOfFn_apply programAt index⟩

/-- Build the four original diamond sources from their directed rational sides. -/
@[noinline] def build (parameter : Rational) (positive : 0 < parameter) : Source parameter :=
  let curves := vectorOfFn diamondSide
  let preparations := DependentVector.ofFn fun side => Prepared.ofCurve (curves side) 0 1
  ofPrepared parameter positive curves (vectorOfFn_apply _) preparations

/-- The computing constructor retains exactly the supplied original curve bank. -/
theorem ofPrepared_curves (parameter : Rational) (positive : 0 < parameter)
    (curves : VectorData RationalCurve 4) (curves_eq : ∀ index, curves index = diamondSide index)
    (preparations : DependentVector (fun index => Prepared (curves index) 0 1)) :
    (ofPrepared parameter positive curves curves_eq preparations).curves = curves := rfl

/-- The computing constructor adopts the same supplied preparation bank, including its original differential caches. -/
theorem ofPrepared_preparations (parameter : Rational) (positive : 0 < parameter)
    (curves : VectorData RationalCurve 4) (curves_eq : ∀ index, curves index = diamondSide index)
    (preparations : DependentVector (fun index => Prepared (curves index) 0 1)) :
    HEq (ofPrepared parameter positive curves curves_eq preparations).preparations preparations := HEq.rfl

variable {parameter : Rational}

/-- The same retained source floor is strictly positive in its original parameter. -/
theorem floor_pos (source : Source parameter) : 0 < source.floor :=
  source.floor_eq.symm ▸ lower_pos parameter source.positive

/-- The retained source ceiling is strictly positive. -/
theorem ceiling_pos (source : Source parameter) : 0 < source.ceiling :=
  source.ceiling_eq.symm ▸ upper_pos parameter source.positive

/-- The same cached reciprocal ceiling is strictly positive. -/
theorem reciprocal_pos (source : Source parameter) : 0 < source.reciprocal :=
  source.reciprocal_eq.symm ▸ Field.inv_pos_direct source.ceiling_pos

/-- Each original expression has genuine whole-cell bounds from that same retained source geometry. -/
theorem bounds (source : Source parameter) (index : Quadrant) :
    RefinementProgram.RationalBounds (source.expressions index) source.floor source.ceiling 1 :=
  bounds_of_eq parameter source.positive index (source.curves index) (source.curves_eq index)
    (source.preparations.get index) (source.expressions index) (source.expressions_eq index)
    source.floor source.ceiling source.floor_eq source.ceiling_eq

/-- The actual retained numerator is constant one on every original side. -/
theorem numerator (source : Source parameter) (index : Quadrant) :
    (source.expressions index).numerator = Basic.constant 1 :=
  (congrArg RationalPolynomial.numerator (source.expressions_eq index)).trans (expression_numerator parameter index)

/-- Actual supplied quotient tangents identify each same retained expression with its original turning coefficient. -/
theorem coefficient (source : Source parameter) (index : Quadrant) (time : Rational)
    (start : 0 ≤ time) (stop : time ≤ 1) :
    (source.expressions index).eval ⟨time, 0⟩ = (source.preparations.get index).turningCoefficient parameter time := by
  have side := source.curves_eq index
  have expression := source.expressions_eq index
  have output := turningExpression_coefficient (source.curves index)
    (⟨(Quadrant.axis index).x, (Quadrant.axis index).y⟩ : Canonical)
    ⟨(Quadrant.axis (Quadrant.next index)).x, (Quadrant.axis (Quadrant.next index)).y⟩ side
    (source.preparations.get index) parameter (source.expressions index) expression time (by
      rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1]
      have bound := ((source.bounds index).2.2 time start stop).1
      have actual := turningExpression_norm (source.curves index)
        (⟨(Quadrant.axis index).x, (Quadrant.axis index).y⟩ : Canonical)
        ⟨(Quadrant.axis (Quadrant.next index)).x, (Quadrant.axis (Quadrant.next index)).y⟩ side
        (source.preparations.get index) parameter (source.expressions index) expression time
      rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1] at actual
      exact (source.floor_pos.trans_le (bound.trans_eq actual)).ne')
  exact output

/-- The exact same original cached program genuinely admits its supplied original side's turning coefficient. -/
theorem admitted (source : Source parameter) (index : Quadrant) :
    (source.programs index).Admits ((source.preparations.get index).turningCoefficient parameter) := by
  rewrite [source.programs_eq index]
  exact (RefinementProgram.ofRationalCaches_admits (source.expressions index) source.floor source.ceiling 1
    source.reciprocal (source.bounds index) source.reciprocal_eq (source.scaledNumerators index)
    (source.residuals index) (source.scaled_eq index) (source.residuals_eq index) source.block source.block_eq).congr
      (source.coefficient index)

/-- The actual parameter-one side coefficient is the reciprocal of its original squared coordinate radius.

The supplied original preparation and expression banks determine the same
coefficient on the closed unit interval. Their actual norm readback and
retained positive denominator floor give the scalar identity on every side.
-/
theorem unit_coefficient (source : Source 1) (index : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (source.preparations.get index).turningCoefficient 1 time =
      (⟨1 / ((1 - time) ^ 2 + time ^ 2), 0⟩ : Canonical) := by
  have denominator : Evaluation.scalarEval time (source.expressions index).denominator =
      (1 - time) ^ 2 + time ^ 2 := by
    rewrite [source.expressions_eq index]
    have actual := expression_norm 1 index
      ((source.preparations.get index).cast (source.curves_eq index)) time
    rewrite [Prepared.cast_position] at actual
    apply actual.trans
    change ((source.curves index).point time).re * ((source.curves index).point time).re +
      1 * ((source.curves index).point time).im * ((source.curves index).point time).im = _
    rewrite [source.curves_eq index]
    exact (show ((diamondSide index).point time).re * ((diamondSide index).point time).re +
      1 * ((diamondSide index).point time).im * ((diamondSide index).point time).im =
        ((diamondSide index).point time).re ^ 2 + ((diamondSide index).point time).im ^ 2 by ring1).trans
      (side_squares index time)
  have nonzero := (source.floor_pos.trans_le ((source.bounds index).2.2 time lower upper).1).ne'
  rewrite [← source.coefficient index time lower upper, RationalPolynomial.eval_scalar _ time nonzero,
    source.numerator index, Evaluation.scalarEval_constant, denominator]
  rfl

/-- The same original parameter-one side program admits its actual reciprocal-radius coefficient. -/
theorem unit_admitted (source : Source 1) (index : Quadrant) :
    (source.programs index).Admits (fun time => (⟨1 / ((1 - time) ^ 2 + time ^ 2), 0⟩ : Canonical)) :=
  (source.admitted index).congr (fun time lower upper => source.unit_coefficient index time lower upper)

/-- The same actual reciprocal prefix has a positive coefficient floor throughout its entire original unit cell. -/
theorem prefix_lower (source : Source parameter) (index : Quadrant) (stage : Nat) (time : Rational)
    (start : 0 ≤ time) (stop : time ≤ 1) :
    source.reciprocal ≤ Evaluation.scalarEval time (Reciprocal.quotientPrefix (source.scaledNumerators index)
      (Reciprocal.powerAndSum (source.residuals index) (source.block * (stage + 1)))) := by
  have actual := (source.bounds index).2.2 time start stop
  have reciprocalPositive : 0 < source.reciprocal :=
    source.reciprocal_eq.symm ▸ Field.inv_pos_direct source.ceiling_pos
  have numerator : Evaluation.scalarEval time (source.scaledNumerators index) = source.reciprocal := by
    rewrite [source.scaled_eq index, source.numerator index, Evaluation.scalarEval_scale,
      Evaluation.scalarEval_constant]
    exact Fraction.Field.mul_one_direct _
  have residualNonnegative : 0 ≤ Evaluation.scalarEval time (source.residuals index) := by
    rewrite [source.residuals_eq index, Reciprocal.residual_eval _ source.ceiling _ time source.reciprocal_eq]
    apply Arithmetic.sub_nonneg_direct
    exact (Field.div_le_iff_pos source.ceiling_pos).mpr (actual.2.1.trans_eq (by ring1))
  have nonempty : 0 < source.block * (stage + 1) := by
    rewrite [source.block_eq]
    exact Nat.mul_pos (Contraction.block_pos source.floor source.ceiling source.floor_pos
      (actual.1.trans actual.2.1)) (Nat.zero_lt_succ stage)
  exact numerator.symm.trans_le (Reciprocal.scaledNumerator_le_quotientPrefix
    (source.scaledNumerators index) (source.residuals index) time (numerator.symm ▸ reciprocalPositive.le)
    residualNonnegative _ nonempty _ rfl)

/-- Each same original constructed stage sample has the derived positive reciprocal-ceiling floor. -/
theorem sample_lower (source : Source parameter) (index : Quadrant) (stage : Nat) :
    source.reciprocal ≤ ((source.programs index).model stage).integralSample.re := by
  rewrite [source.programs_eq index, RefinementProgram.ofRationalCaches_model, PathModel.singleton_integralSample]
  exact RefinementProgram.le_rationalCell_sample _ _ _ _ _ _ _ (source.prefix_lower index stage)

/-- Each actual constructed side sample is real at every original stage. -/
theorem sample_im (source : Source parameter) (index : Quadrant) (stage : Nat) :
    ((source.programs index).model stage).integralSample.im = 0 := by
  rewrite [source.programs_eq index, RefinementProgram.ofRationalCaches_model, PathModel.singleton_integralSample]
  exact RefinementProgram.rationalCell_sample_im _ _ _ _ _ _

/-- Retain the four original source programs in their actual counterclockwise order. -/
@[expose] def word (source : Source parameter) : List RefinementProgram :=
  [source.programs 0, source.programs 1, source.programs 2, source.programs 3]

/-- The exact same retained four-side stage sum has the derived rational positive period floor. -/
theorem period_sample_lower (source : Source parameter) (stage : Nat) :
    4 * source.reciprocal ≤ ((RefinementProgram.geometricSum source.word).sample stage).re := by
  have pairs := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (source.sample_lower 0 stage) (source.sample_lower 1 stage))
    (Arithmetic.add_le_add_direct (source.sample_lower 2 stage) (source.sample_lower 3 stage))
  change _ ≤ (((source.programs 0).model stage).integralSample +
    (((source.programs 1).model stage).integralSample +
      (((source.programs 2).model stage).integralSample +
        (((source.programs 3).model stage).integralSample + 0)))).re
  dsimp only [Basic.add_re, Basic.zero_re]
  exact (show 4 * source.reciprocal =
    (source.reciprocal + source.reciprocal) + (source.reciprocal + source.reciprocal) by ring1).trans_le
      (pairs.trans_eq (by ring1))

/-- The same actual four-side sum is real at every original stage. -/
theorem period_sample_im (source : Source parameter) (stage : Nat) :
    ((RefinementProgram.geometricSum source.word).sample stage).im = 0 := by
  change (((source.programs 0).model stage).integralSample +
    (((source.programs 1).model stage).integralSample +
      (((source.programs 2).model stage).integralSample +
        (((source.programs 3).model stage).integralSample + 0)))).im = 0
  rewrite [Basic.add_im, Basic.add_im, Basic.add_im, Basic.add_im, source.sample_im 0 stage,
    source.sample_im 1 stage, source.sample_im 2 stage, source.sample_im 3 stage]
  rfl

/-- Read the constructed period floor in its original quadratic parameter, without changing units. -/
theorem period_floor (source : Source parameter) : 4 * source.reciprocal = 4 / (1 + parameter) := by
  rewrite [source.reciprocal_eq, source.ceiling_eq]
  exact (Fraction.Field.div_eq_mul_inv_direct _ _).symm

/-- The derived floor for these same constructed stage sums is strictly positive. -/
theorem period_floor_pos (source : Source parameter) : 0 < 4 * source.reciprocal :=
  Arithmetic.mul_pos_direct (by decide) source.reciprocal_pos

/-- Compare the actual bank with independently retained programs admitting the same original coefficients.

Both ordered output folds and the operational comparison are constructed
once. The target programs need no matching presentation or early-sample
floor; their actual whole-cell admissions supply the comparison payments.
-/
@[expose] def compare (source : Source parameter) (target : VectorData RefinementProgram 4)
    (admitted : ∀ index, (target index).Admits ((source.preparations.get index).turningCoefficient parameter)) :
    RefinementProgram.OutputSumComparison source.word [target 0, target 1, target 2, target 3] :=
  RefinementProgram.outputSum_map_compare (fun index : Quadrant => source.programs index) (fun index => target index)
    (fun index first last first_eq last_eq =>
      ((first_eq.symm ▸ source.admitted index) : first.Admits
        ((source.preparations.get index).turningCoefficient parameter)).output_equivalent
          ((last_eq.symm ▸ admitted index) : last.Admits
            ((source.preparations.get index).turningCoefficient parameter))) [0, 1, 2, 3]

/-- Adopt the complete original source bank at an exactly equal retained determinant parameter.

Only the index changes. Every original curve, differential, expression,
program, bound and finite schedule is retained; no Source factory runs.
-/
def cast (source : Source parameter) {target : Rational} (same : parameter = target) : Source target :=
  Eq.ndrec (motive := Source) source same

/-- Exact parameter-index adoption retains the complete original source owner and every cache. -/
theorem cast_original (source : Source parameter) {target : Rational} (same : parameter = target) :
    HEq (source.cast same) source := by
  cases same
  exact HEq.rfl

/-- Exact parameter-index adoption retains the same complete original program vector. -/
theorem cast_programs (source : Source parameter) {target : Rational} (same : parameter = target) :
    (source.cast same).programs = source.programs := by
  cases same
  rfl

/-- Exact parameter-index adoption retains the same ordered original program occurrence word. -/
theorem cast_word (source : Source parameter) {target : Rational} (same : parameter = target) :
    (source.cast same).word = source.word := by
  cases same
  rfl

/-- Opposite original diamond sides have equal actual angular source coefficients in every retained positive parameter.

The same source expressions have their certified numerator one and genuine
norm denominators. The two original affine sides are spatial negatives, so
their parameter-weighted norms agree. Whole-side floors exclude both poles;
no quarter-period equality, source output or division is assumed.
-/
theorem opposite_coefficient (source : Source parameter) (index : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (source.preparations.get (Quadrant.next (Quadrant.next index))).turningCoefficient parameter time =
      (source.preparations.get index).turningCoefficient parameter time := by
  have norm (selected : Quadrant) :
      Evaluation.scalarEval time (source.expressions selected).denominator =
        (⟨((diamondSide selected).point time).re, ((diamondSide selected).point time).im⟩ :
          Purelib.Algebra.Quadratic.Pair Rational parameter).norm := by
    rewrite [source.expressions_eq selected]
    exact expression_norm parameter selected
      ((source.preparations.get selected).cast (source.curves_eq selected)) time
  have opposite : (diamondSide (Quadrant.next (Quadrant.next index))).point time =
      -(diamondSide index).point time := by
    have cases : ∀ selected : Quadrant,
        selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 := by decide
    rcases cases index with rfl | rfl | rfl | rfl
    all_goals
      rewrite [diamondSide, diamondSide, segment_point, segment_point]
      apply Purelib.Data.Gaussian.Basic.ext
    · change -1 + time * (0 - -1) = -(1 + time * (0 - 1))
      ring1
    · change 0 + time * (-1 - 0) = -(0 + time * (1 - 0))
      ring1
    · change 0 + time * (1 - 0) = -(0 + time * (-1 - 0))
      ring1
    · change -1 + time * (0 - -1) = -(1 + time * (0 - 1))
      ring1
    · change 1 + time * (0 - 1) = -(-1 + time * (0 - -1))
      ring1
    · change 0 + time * (1 - 0) = -(0 + time * (-1 - 0))
      ring1
    · change 0 + time * (-1 - 0) = -(0 + time * (1 - 0))
      ring1
    · change 1 + time * (0 - 1) = -(-1 + time * (0 - -1))
      ring1
  have denominator :
      Evaluation.scalarEval time (source.expressions (Quadrant.next (Quadrant.next index))).denominator =
        Evaluation.scalarEval time (source.expressions index).denominator := by
    rewrite [norm, norm, opposite]
    dsimp only [Purelib.Algebra.Quadratic.Pair.norm]
    simp only [-eq_self, -iff_self, Basic.neg_re, Basic.neg_im]
    ring1
  have first := (source.floor_pos.trans_le
    ((source.bounds (Quadrant.next (Quadrant.next index))).2.2 time lower upper).1).ne'
  have last := (source.floor_pos.trans_le ((source.bounds index).2.2 time lower upper).1).ne'
  apply (source.coefficient (Quadrant.next (Quadrant.next index)) time lower upper).symm.trans
  apply Eq.trans _ (source.coefficient index time lower upper)
  rewrite [RationalPolynomial.eval_scalar _ time first, RationalPolynomial.eval_scalar _ time last,
    source.numerator, source.numerator, Evaluation.scalarEval_constant, denominator]
  rfl

end Source

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
