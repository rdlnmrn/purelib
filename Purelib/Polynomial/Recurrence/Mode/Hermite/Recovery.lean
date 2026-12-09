module

import Purelib.Polynomial.Recurrence.Mode.Hermite.Solution
public import Purelib.Polynomial.Recurrence.Mode.Hermite.Shift.Inverse
public import Purelib.LinearAlgebra.Matrix.Reading.Power
public import Purelib.Data.Rat.SmallWidth
public import Purelib.Data.List.Search
public import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.Ring

/-!
# Paid recovery from an original complete late mode window

The original full Hermite inverse and transition remain the source owners.
A source-fixed request chooses a late window and a multiplication-error
tolerance before a Gaussian reading is supplied. Only physically outside
tags are inverted; a positive physical coefficient bound is separate from
formal nonzeroness in the original coefficient ring.
-/

public section

namespace Purelib.Polynomial.Recurrence.Mode.Hermite.Recovery

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Vector.Basic
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Ring (Weight GaussianReading)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Purelib.Polynomial.Dense.Roots

variable {K : Type*} [CommRing K]
variable {blocks : List (Block K)} {differences : SquareMatrix K blocks.length}
variable {word : List (Fin blocks.length)}

/-- The original complete late row table at a retained natural starting index. -/
abbrev LateMatrix (basis : Hermite blocks differences word) (start : Nat) :=
  basis.horizonFrom start word.length

/-- The same original coefficient vector combined through its complete late row table. -/
abbrev LateValues (matrix : Rectangular K word.length word.length) (coefficients : Vec K word.length) :=
  Rectangular.apply matrix coefficients

/-- The original finite transition at the same retained root occurrences. -/
abbrev Transition (basis : Hermite blocks differences word) :=
  Shift.transition (point blocks) word basis.occurrences

/-- The same retained original full inverse, without constructing another coordinate basis. -/
abbrev Coordinates (basis : Hermite blocks differences word) := basis.inverse.inverse

namespace Request

set_option genInjectivity false in
/-- Nonnegativity and defining equalities for cached Hermite coordinate and coefficient weights. -/
structure WeightsLaws (basis : Hermite blocks differences word) (weight : Weight K) (gain : Rational)
    (coefficients : Vec K word.length) (coordinateWeights : Rectangular Rational word.length word.length)
    (coefficientWeights : Vec Rational word.length) (factor coordinateTotal amplification : Rational) : Prop where
  /-- The fixed reading gain is nonnegative. -/
  gainNonnegative : 0 ≤ gain
  /-- The stored inverse-entry weights read the original inverse exactly. -/
  coordinateWeights_eq : ∀ row column, coordinateWeights row column = weight.value (Coordinates basis row column)
  /-- Each stored coefficient weight reads the original coefficient exactly. -/
  coefficientWeights_eq : ∀ column, coefficientWeights column = weight.value (coefficients column)
  /-- The factor uses the original complete word dimension. -/
  factor_eq : factor = (2 : Rational) ^ word.length
  /-- The total consumes the same stored inverse-entry weights. -/
  coordinateTotal_eq : coordinateTotal = sumFin (fun row => sumFin (fun column => coordinateWeights row column))
  /-- Amplification uses the same finite factor, fixed gain and original inverse weights. -/
  amplification_eq : amplification = factor * factor * gain * coordinateTotal

set_option genInjectivity false in
/-- Source-fixed coordinate/coefficient weight caches and finite amplification bound. -/
structure Weights (basis : Hermite blocks differences word) (weight : Weight K) (gain : Rational)
    (coefficients : Vec K word.length) where
  /-- Source weights of the same original coordinate inverse. -/
  coordinateWeights : Rectangular Rational word.length word.length
  /-- Source weights of the same original coefficient vector. -/
  coefficientWeights : Vec Rational word.length
  /-- The common original finite squared-triangle factor. -/
  factor : Rational
  /-- A once-computed original inverse-weight total. -/
  coordinateTotal : Rational
  /-- The source-fixed amplification bound from a small complete window to its recovered coordinate. -/
  amplification : Rational
  /-- Nonnegativity and defining equalities for the cached weights and amplification bound. -/
  laws : WeightsLaws basis weight gain coefficients coordinateWeights coefficientWeights factor coordinateTotal
    amplification

namespace Weights

/-- The fixed reading gain is nonnegative. -/
theorem gainNonnegative {basis : Hermite blocks differences word} {weight : Weight K} {gain : Rational}
    {coefficients : Vec K word.length} (weights : Weights basis weight gain coefficients) : 0 ≤ gain :=
  weights.laws.gainNonnegative

/-- The stored inverse-entry weights read the original inverse exactly. -/
theorem coordinateWeights_eq {basis : Hermite blocks differences word} {weight : Weight K} {gain : Rational}
    {coefficients : Vec K word.length} (weights : Weights basis weight gain coefficients)
    (row column : Fin word.length) :
    weights.coordinateWeights row column = weight.value (Coordinates basis row column) :=
  weights.laws.coordinateWeights_eq row column

/-- Each stored coefficient weight reads the original coefficient exactly. -/
theorem coefficientWeights_eq {basis : Hermite blocks differences word} {weight : Weight K} {gain : Rational}
    {coefficients : Vec K word.length} (weights : Weights basis weight gain coefficients)
    (column : Fin word.length) :
    weights.coefficientWeights column = weight.value (coefficients column) :=
  weights.laws.coefficientWeights_eq column

/-- The factor uses the original complete word dimension. -/
theorem factor_eq {basis : Hermite blocks differences word} {weight : Weight K} {gain : Rational}
    {coefficients : Vec K word.length} (weights : Weights basis weight gain coefficients) :
    weights.factor = (2 : Rational) ^ word.length :=
  weights.laws.factor_eq

/-- The total consumes the same stored inverse-entry weights. -/
theorem coordinateTotal_eq {basis : Hermite blocks differences word} {weight : Weight K} {gain : Rational}
    {coefficients : Vec K word.length} (weights : Weights basis weight gain coefficients) :
    weights.coordinateTotal = sumFin (fun row => sumFin (fun column => weights.coordinateWeights row column)) :=
  weights.laws.coordinateTotal_eq

/-- Amplification uses the same finite factor, fixed gain and original inverse weights. -/
theorem amplification_eq {basis : Hermite blocks differences word} {weight : Weight K} {gain : Rational}
    {coefficients : Vec K word.length} (weights : Weights basis weight gain coefficients) :
    weights.amplification = weights.factor * weights.factor * gain * weights.coordinateTotal :=
  weights.laws.amplification_eq

end Weights

set_option genInjectivity false in
/-- Pre-observation outside-floor thresholds, partial-inverse width, and common late starting index. -/
structure Window (floor lower target amplification : Rational) (dimension : Nat) where
  /-- The common original outside floor is strictly above one. -/
  floorAboveOne : 1 < floor
  /-- The queried physical coefficient threshold is positive. -/
  lowerPositive : 0 < lower
  /-- The desired finite-window quadrance bound is positive. -/
  targetPositive : 0 < target
  /-- The retained positive width selecting the partial-inverse entry bound. -/
  inverseWidth : Rational
  /-- The width pays the original requested window bound and physical coefficient threshold. -/
  inverseWidth_eq : inverseWidth = SmallWidth.shrinkingWidth (amplification * target) (lower / 8)
  /-- One original common reciprocal-mode request, prepared before root observations. -/
  inverse : InverseRequest floor dimension (inverseWidth ^ 2)
  /-- That request is the original producer on the retained source-fixed width. -/
  inverse_eq : inverse = InverseRequest.prepare floor floorAboveOne dimension
    (inverseWidth ^ 2) inverse.epsilonPositive
  /-- The selected common late starting index. -/
  start : Nat
  /-- The complete late window starts at the original inverse request's sufficient common index. -/
  start_eq : start = inverse.index

set_option genInjectivity false in
/-- Materialized formal late row table, combined vector, and weight-bounded application caches. -/
structure LateSystem (basis : Hermite blocks differences word) (weight : Weight K)
    (coefficients : Vec K word.length) (start : Nat) where
  /-- The actual original complete late mode row table, computed once. -/
  matrix : Rectangular K word.length word.length
  /-- The row table belongs to the same basis and late index. -/
  matrix_eq : matrix = LateMatrix basis start
  /-- The same actual formal combination over that retained late table. -/
  values : Vec K word.length
  /-- The combined vector consumes the retained late matrix exactly once. -/
  values_eq : values = LateValues matrix coefficients
  /-- Paid source weights for the same retained late matrix and coefficient vector. -/
  application : Reading.Application weight matrix coefficients
  /-- Paid source weights for the original full inverse acting on the retained late combination. -/
  extraction : Reading.Application weight (Coordinates basis) values

set_option genInjectivity false in
/-- Defining equalities for the transition propagation error scan and tolerance width. -/
structure ErrorBudgetLaws (basis : Hermite blocks differences word) (weight : Weight K)
    (values : Vec K word.length)
    (extraction : Reading.Application weight (Coordinates basis) values)
    (factor inverseWidth lower : Rational)
    (transition : SquareMatrix K word.length)
    (powerError : Rational) (errors : Vec Rational word.length)
    (errorTotal width : Rational) : Prop where
  /-- The transition retains the original roots, word and occurrence table. -/
  transition_eq : transition = Transition basis
  /-- Every error coefficient consumes the original extraction and retained power-error endpoint. -/
  errors_eq : errors = extraction.outputCoefficients (vectorOfFn fun _ => powerError)
  /-- The total consumes the retained row-error vector. -/
  errorTotal_eq : errorTotal = sumFin (fun row => errors row)
  /-- The tolerance pays the same partial inverse and original row-error total. -/
  width_eq : width = SmallWidth.shrinkingWidth (factor * inverseWidth ^ 2 * errorTotal) (lower / 8)

set_option genInjectivity false in
/-- Transition propagation error scan and source-fixed multiplication-error tolerance width. -/
structure ErrorBudget (basis : Hermite blocks differences word) (weight : Weight K) (gain : Rational)
    (coefficients values : Vec K word.length)
    (extraction : Reading.Application weight (Coordinates basis) values)
    (factor inverseWidth lower : Rational) (start : Nat) where
  /-- The one original transition matrix. -/
  transition : SquareMatrix K word.length
  /-- Paid source weights for the same original transition and coefficient vector. -/
  propagation : Reading.Application weight transition coefficients
  /-- One rational error scan through the original late index, without formal trajectory evaluation. -/
  powers : Reading.Power.Parameters propagation gain start
  /-- The computed per-row discrepancy coefficients after exact full-basis recovery. -/
  errors : Vec Rational word.length
  /-- The once-computed total of those same discrepancy coefficients. -/
  errorTotal : Rational
  /-- The original source-fixed multiplication-error tolerance width. -/
  width : Rational
  /-- Defining equalities for the transition, row discrepancy coefficients, total, and tolerance width. -/
  laws : ErrorBudgetLaws basis weight values extraction factor inverseWidth lower
    transition (powers.table ⟨start, Nat.lt_succ_self start⟩).2 errors errorTotal width

namespace ErrorBudget

/-- The transition retains the original roots, word and occurrence table. -/
theorem transition_eq {basis : Hermite blocks differences word} {weight : Weight K} {gain : Rational}
    {coefficients values : Vec K word.length}
    {extraction : Reading.Application weight (Coordinates basis) values}
    {factor inverseWidth lower : Rational} {start : Nat}
    (budget : ErrorBudget basis weight gain coefficients values extraction factor inverseWidth lower start) :
    budget.transition = Transition basis :=
  budget.laws.transition_eq

/-- Every error coefficient consumes the original extraction and retained power-error endpoint. -/
theorem errors_eq {basis : Hermite blocks differences word} {weight : Weight K} {gain : Rational}
    {coefficients values : Vec K word.length}
    {extraction : Reading.Application weight (Coordinates basis) values}
    {factor inverseWidth lower : Rational} {start : Nat}
    (budget : ErrorBudget basis weight gain coefficients values extraction factor inverseWidth lower start) :
    budget.errors = extraction.outputCoefficients
      (vectorOfFn fun _ => (budget.powers.table ⟨start, Nat.lt_succ_self start⟩).2) :=
  budget.laws.errors_eq

/-- The total consumes the retained row-error vector. -/
theorem errorTotal_eq {basis : Hermite blocks differences word} {weight : Weight K} {gain : Rational}
    {coefficients values : Vec K word.length}
    {extraction : Reading.Application weight (Coordinates basis) values}
    {factor inverseWidth lower : Rational} {start : Nat}
    (budget : ErrorBudget basis weight gain coefficients values extraction factor inverseWidth lower start) :
    budget.errorTotal = sumFin (fun row => budget.errors row) :=
  budget.laws.errorTotal_eq

/-- The tolerance pays the same partial inverse and original row-error total. -/
theorem width_eq {basis : Hermite blocks differences word} {weight : Weight K} {gain : Rational}
    {coefficients values : Vec K word.length}
    {extraction : Reading.Application weight (Coordinates basis) values}
    {factor inverseWidth lower : Rational} {start : Nat}
    (budget : ErrorBudget basis weight gain coefficients values extraction factor inverseWidth lower start) :
    budget.width = SmallWidth.shrinkingWidth (factor * inverseWidth ^ 2 * budget.errorTotal) (lower / 8) :=
  budget.laws.width_eq

end ErrorBudget

end Request

set_option genInjectivity false in
/-- Source-fixed caches paying recovery of one queried physical outside coordinate.

The physical coefficient threshold and desired window bound precede every
observation. The original late table, combined vector and source-weight
tables are materialized once. Rational propagation bounds use the original
transition without computing a second formal power trajectory.
-/
structure Request (basis : Hermite blocks differences word) (weight : Weight K) (gain : Rational)
    (coefficients : Vec K word.length) (selected : Fin blocks.length → Bool)
    (floor lower target : Rational) where
  /-- Source weights for the coordinate inverse and coefficients, with their amplification bound. -/
  weights : Request.Weights basis weight gain coefficients
  /-- Outside-floor thresholds, partial-inverse width, and common late starting index. -/
  window : Request.Window floor lower target weights.amplification word.length
  /-- Materialized formal late row table, combined vector, and application/extraction weight caches. -/
  late : Request.LateSystem basis weight coefficients window.start
  /-- Transition propagation scan, per-row discrepancy coefficients, and tolerance width. -/
  budget : Request.ErrorBudget basis weight gain coefficients late.values late.extraction
    weights.factor window.inverseWidth lower window.start

namespace Request

variable {basis : Hermite blocks differences word} {weight : Weight K} {gain : Rational}
variable {coefficients : Vec K word.length} {selected : Fin blocks.length → Bool} {floor lower target : Rational}

/-- The same stored coordinate-entry weights are nonnegative. -/
theorem coordinateWeight_nonnegative (request : Request basis weight gain coefficients selected floor lower target)
    (row column : Fin word.length) : 0 ≤ request.weights.coordinateWeights row column := by
  rewrite [request.weights.coordinateWeights_eq]
  exact weight.nonnegative _

/-- The original retained coordinate-weight total is nonnegative. -/
theorem coordinateTotal_nonnegative (request : Request basis weight gain coefficients selected floor lower target) :
    0 ≤ request.weights.coordinateTotal := by
  rewrite [request.weights.coordinateTotal_eq]
  exact weight_sum_nonnegative _ fun row => weight_sum_nonnegative _ (request.coordinateWeight_nonnegative row)

/-- The original finite amplification coefficient is nonnegative. -/
theorem amplification_nonnegative (request : Request basis weight gain coefficients selected floor lower target) :
    0 ≤ request.weights.amplification := by
  rewrite [request.weights.amplification_eq, request.weights.factor_eq]
  exact Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct
      (Arithmetic.pow_nonneg_direct (by decide) _) (Arithmetic.pow_nonneg_direct (by decide) _))
      request.weights.gainNonnegative) request.coordinateTotal_nonnegative

/-- The retained source-fixed row discrepancy coefficients are nonnegative. -/
theorem error_nonnegative (request : Request basis weight gain coefficients selected floor lower target)
    (row : Fin word.length) : 0 ≤ request.budget.errors row := by
  rewrite [request.budget.errors_eq]
  exact request.late.extraction.outputCoefficient_nonnegative _
    (fun column => (vectorOfFn_apply _ column).symm ▸ (request.budget.powers.table_nonnegative _).2) row

/-- The same retained row-error total is nonnegative. -/
theorem errorTotal_nonnegative (request : Request basis weight gain coefficients selected floor lower target) :
    0 ≤ request.budget.errorTotal := by
  rewrite [request.budget.errorTotal_eq]
  exact weight_sum_nonnegative _ request.error_nonnegative

/-- The source-fixed recovery tolerance is the square of its retained positive width. -/
@[expose] def tolerance (request : Request basis weight gain coefficients selected floor lower target) : Rational :=
  request.budget.width ^ 2

/-- The original computed endpoint tolerance is strictly positive. -/
theorem tolerance_positive (request : Request basis weight gain coefficients selected floor lower target) :
    0 < request.tolerance := by
  apply Arithmetic.pow_pos_direct
  rewrite [request.budget.width_eq]
  exact SmallWidth.shrinkingWidth_pos
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct
      (by rewrite [request.weights.factor_eq]; exact Arithmetic.pow_nonneg_direct (by decide) _)
      (Arithmetic.sq_nonneg_direct _)) request.errorTotal_nonnegative)
    (Field.div_pos_direct request.window.lowerPositive (by decide))

/-- Prepare one complete original late-window recovery request before any Gaussian observation.

All formal matrices and the combined late vector are retained once. The
three original application caches reuse the same original coefficient
weights, and extraction uses the certified combined-vector weight bounds
instead of reading that vector's source weights again.
-/
@[expose] def prepare (basis : Hermite blocks differences word) (weight : Weight K)
    (gain : Rational) (gainNonnegative : 0 ≤ gain) (coefficients : Vec K word.length)
    (selected : Fin blocks.length → Bool) (floor : Rational) (floorAboveOne : 1 < floor)
    (lower : Rational) (lowerPositive : 0 < lower) (target : Rational) (targetPositive : 0 < target) :
    Request basis weight gain coefficients selected floor lower target := by
  let coordinateWeights := Rectangular.ofFn fun row column => weight.value (Coordinates basis row column)
  have coordinateBound : ∀ row column, weight.value (Coordinates basis row column) ≤
      coordinateWeights row column := fun row column =>
        (Rectangular.ofFn_apply (fun row column => weight.value (Coordinates basis row column)) row column).symm.le
  let coefficientWeights := vectorOfFn fun column => weight.value (coefficients column)
  have coefficientBound : ∀ column, weight.value (coefficients column) ≤ coefficientWeights column :=
    fun column => (vectorOfFn_apply (fun column => weight.value (coefficients column)) column).symm.le
  let factor := (2 : Rational) ^ word.length
  let coordinateTotal := sumFin fun row => sumFin fun column => coordinateWeights row column
  let amplification := factor * factor * gain * coordinateTotal
  have coordinateNN : 0 ≤ coordinateTotal := weight_sum_nonnegative _ fun row =>
    weight_sum_nonnegative _ fun column => (weight.nonnegative _).trans (coordinateBound row column)
  have amplificationNN : 0 ≤ amplification := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct
      (Arithmetic.pow_nonneg_direct (by decide) _) (Arithmetic.pow_nonneg_direct (by decide) _))
      gainNonnegative) coordinateNN
  have eighthPositive : 0 < lower / 8 := Field.div_pos_direct lowerPositive (by decide)
  let inverseWidth := SmallWidth.shrinkingWidth (amplification * target) (lower / 8)
  have inversePositive : 0 < inverseWidth ^ 2 := Arithmetic.pow_pos_direct
    (SmallWidth.shrinkingWidth_pos (Arithmetic.mul_nonneg_direct amplificationNN targetPositive.le)
      eighthPositive) 2
  let inverse := InverseRequest.prepare floor floorAboveOne word.length (inverseWidth ^ 2) inversePositive
  let start := inverse.index
  let matrix := LateMatrix basis start
  let values := LateValues matrix coefficients
  let matrixWeights := Rectangular.ofFn fun row column => weight.value (matrix row column)
  let application := Reading.Application.prepare weight matrix coefficients matrixWeights
    (fun row column => (Rectangular.ofFn_apply (fun row column => weight.value (matrix row column))
      row column).symm.le) coefficientWeights coefficientBound
  let valueWeights := vectorOfFn fun row => weight.multiplier * application.coefficients row
  let extraction := Reading.Application.prepare weight (Coordinates basis) values coordinateWeights coordinateBound
    valueWeights (fun row => (application.weight_bound row).trans_eq
      (vectorOfFn_apply (fun row => weight.multiplier * application.coefficients row) row).symm)
  let transition := Transition basis
  let transitionWeights := Rectangular.ofFn fun row column => weight.value (transition row column)
  let propagation := Reading.Application.prepare weight transition coefficients transitionWeights
    (fun row column => (Rectangular.ofFn_apply (fun row column => weight.value (transition row column))
      row column).symm.le) coefficientWeights coefficientBound
  let powers := Reading.Power.Parameters.prepare propagation gain gainNonnegative start
  let errors := extraction.outputCoefficients
    (vectorOfFn fun _ => (powers.table ⟨start, Nat.lt_succ_self start⟩).2)
  let errorTotal := sumFin fun row => errors row
  let width := SmallWidth.shrinkingWidth (factor * inverseWidth ^ 2 * errorTotal) (lower / 8)
  exact
    { weights :=
        { coordinateWeights, coefficientWeights, factor, coordinateTotal, amplification
          laws := by
            exact
              { gainNonnegative
                coordinateWeights_eq := fun row column =>
                  Rectangular.ofFn_apply (fun row column => weight.value (Coordinates basis row column)) row column
                coefficientWeights_eq := fun column =>
                  vectorOfFn_apply (fun column => weight.value (coefficients column)) column
                factor_eq := rfl
                coordinateTotal_eq := rfl
                amplification_eq := rfl } }
      window :=
        { floorAboveOne, lowerPositive, targetPositive
          inverseWidth, inverseWidth_eq := rfl, inverse, inverse_eq := rfl, start, start_eq := rfl }
      late := { matrix, matrix_eq := rfl, values, values_eq := rfl, application, extraction }
      budget :=
        { transition, propagation, powers, errors, errorTotal, width
          laws := by
            exact
              { transition_eq := rfl
                errors_eq := rfl
                errorTotal_eq := rfl
                width_eq := rfl } } }

/-- The retained late combination is recovered by the same original transition power.

This identity is entirely in the original ring. It requires no root
inverse, physical reading, lower coefficient bound or field assumption.
-/
theorem extraction_eq (request : Request basis weight gain coefficients selected floor lower target) :
    Rectangular.apply (Coordinates basis) request.late.values =
      Reading.Power.trajectory request.budget.transition coefficients request.window.start := by
  calc
    Rectangular.apply (Coordinates basis) request.late.values =
        Rectangular.apply (Coordinates basis) (LateValues (LateMatrix basis request.window.start) coefficients) := by
      rewrite [request.late.values_eq, request.late.matrix_eq]
      rfl
    _ = Reading.Power.trajectory (Transition basis) coefficients request.window.start :=
      basis.coordinates_horizonFrom request.window.start coefficients
    _ = Reading.Power.trajectory request.budget.transition coefficients request.window.start := by
      rewrite [request.budget.transition_eq]
      rfl

/-- The original partial inverse entry bound pays a small observed late window with a strict margin. -/
theorem inverse_margin (request : Request basis weight gain coefficients selected floor lower target) :
    request.window.inverseWidth ^ 2 * request.weights.amplification * target < lower / 8 := by
  have sufficient := SmallWidth.coefficient_mul_shrinkingWidth_sq_lt
    (Arithmetic.mul_nonneg_direct request.amplification_nonnegative request.window.targetPositive.le)
    (Field.div_pos_direct request.window.lowerPositive (by decide : (0 : Rational) < 8))
  rewrite [← request.window.inverseWidth_eq] at sufficient
  exact (show request.window.inverseWidth ^ 2 * request.weights.amplification * target =
    request.weights.amplification * target * request.window.inverseWidth ^ 2 by ring1).trans_lt sufficient

/-- The computed endpoint multiplication tolerance pays all retained recovery row errors. -/
theorem error_margin (request : Request basis weight gain coefficients selected floor lower target)
    (error : Rational) (paid : error ≤ request.tolerance) :
    error * (request.weights.factor * request.window.inverseWidth ^ 2 * request.budget.errorTotal) < lower / 8 := by
  have coefficientNN : 0 ≤ request.weights.factor * request.window.inverseWidth ^ 2 * request.budget.errorTotal :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct
      (by rewrite [request.weights.factor_eq]; exact Arithmetic.pow_nonneg_direct (by decide) _)
      (Arithmetic.sq_nonneg_direct _)) request.errorTotal_nonnegative
  have sufficient := SmallWidth.coefficient_mul_shrinkingWidth_sq_lt coefficientNN
    (Field.div_pos_direct request.window.lowerPositive (by decide : (0 : Rational) < 8))
  rewrite [← request.budget.width_eq] at sufficient
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct paid coefficientNN).trans_lt
    ((mul_comm request.tolerance _).trans_lt sufficient)

/-- The Gaussian product of the same original inverse and late-vector readings pays exact formal recovery.

The physical transition and coefficient vector are pointwise readbacks of
the retained originals. The original algebraic identity transports the
power bound; it does not assert multiplicativity of the Gaussian reading.
-/
theorem output_bound (request : Request basis weight gain coefficients selected floor lower target)
    {scalar : Canonical → K} (reading : GaussianReading weight scalar) (gainEq : reading.gain = gain)
    (observedTransition : SquareMatrix Canonical word.length)
    (transitionEq : ∀ row column, observedTransition row column = reading.read (request.budget.transition row column))
    (observedCoefficients : Vec Canonical word.length)
    (coefficientEq : ∀ column, observedCoefficients column = reading.read (coefficients column))
    (row : Fin word.length) :
    Norm.Basic.normSq (sumFin (fun column => reading.read (Coordinates basis row column) *
      reading.read (request.late.values column)) -
        Reading.Power.trajectory observedTransition observedCoefficients request.window.start row) ≤
      reading.error * request.budget.errors row := by
  rewrite [request.budget.errors_eq]
  apply request.late.extraction.output_bound reading _ _ _ row
  intro index
  rewrite [vectorOfFn_apply]
  exact request.budget.powers.bound_of_trajectories reading gainEq observedTransition transitionEq
    observedCoefficients coefficientEq ⟨request.window.start, Nat.lt_succ_self request.window.start⟩
    (Rectangular.apply (Coordinates basis) request.late.values) request.extraction_eq
    (Reading.Power.trajectory observedTransition observedCoefficients request.window.start) rfl index

end Request

variable {basis : Hermite blocks differences word} {weight : Weight K} {gain : Rational}
variable {coefficients : Vec K word.length} {selected : Fin blocks.length → Bool} {floor lower target : Rational}

namespace Observation

set_option genInjectivity false in
/-- Observed physical roots, selected outside reciprocals, and physical transition matrix. -/
structure RootData (basis : Hermite blocks differences word) (selected : Fin blocks.length → Bool)
    {scalar : Canonical → K} (reading : GaussianReading weight scalar) where
  /-- Original root readings, once per original block. -/
  roots : Vec Canonical blocks.length
  /-- Every root cache reads the same original block point. -/
  roots_eq : ∀ tag, roots tag = reading.read (point blocks tag)
  /-- Actual Gaussian reciprocals only at selected original outside tags. -/
  reciprocals : Vec Canonical blocks.length
  /-- Unselected tags store zero without computing their reciprocal. -/
  reciprocals_eq : ∀ tag, reciprocals tag = if selected tag = true then Field.inv (roots tag) else 0
  /-- The original transition interpreted at the same cached physical roots. -/
  transition : SquareMatrix Canonical word.length
  /-- The physical transition uses the same original word and occurrence cache. -/
  transition_eq : transition = Shift.transition (fun tag => roots tag) word basis.occurrences

set_option genInjectivity false in
/-- Once-read Gaussian coordinate inverse, coefficient vector, and late-window values. -/
structure Readbacks (request : Request basis weight gain coefficients selected floor lower target)
    {scalar : Canonical → K} (reading : GaussianReading weight scalar) where
  /-- The same original full inverse read once per entry. -/
  coordinates : SquareMatrix Canonical word.length
  /-- Every observed inverse entry reads the retained original full inverse. -/
  coordinates_eq : ∀ row column, coordinates row column = reading.read (Coordinates basis row column)
  /-- The same original coefficient vector read once per entry. -/
  coefficientValues : Vec Canonical word.length
  /-- Every physical coefficient reads the same original formal coefficient. -/
  coefficientValues_eq : ∀ column, coefficientValues column = reading.read (coefficients column)
  /-- The actual original late combination read once per entry. -/
  values : Vec Canonical word.length
  /-- Every observed late entry reads the same retained original combination. -/
  values_eq : ∀ row, values row = reading.read (request.late.values row)

set_option genInjectivity false in
/-- Defining equalities for the outside-only partial inverse, observed recovery actions, and search. -/
structure RecoveryActionLaws (request : Request basis weight gain coefficients selected floor lower target)
    (reciprocals : Vec Canonical blocks.length) (coordinates : SquareMatrix Canonical word.length)
    (values : Vec Canonical word.length) (inverse : SquareMatrix Canonical word.length)
    (extracted recovered : Vec Canonical word.length) (search : Option (Fin word.length)) : Prop where
  /-- Every inverse coefficient uses the same original tags, orders and retained outside reciprocals. -/
  inverse_eq : inverse = Shift.inversePower (fun tag => reciprocals tag) selected word basis.occurrences
    request.window.start
  /-- The first observed action consumes the retained coordinate and late-value caches. -/
  extracted_eq : extracted = Rectangular.apply coordinates values
  /-- The second observed action consumes the retained partial inverse and extracted vector. -/
  recovered_eq : recovered = Rectangular.apply inverse extracted
  /-- The cached search retains the original increasing window-index order and requested bound. -/
  search_eq : search = (List.ofFn fun index : Fin word.length => index).find?
    (fun index => decide (target < Norm.Basic.normSq (values index)))

set_option genInjectivity false in
/-- Outside-only partial inverse, two-stage observed recovery actions, and late-window search. -/
structure RecoveryAction (request : Request basis weight gain coefficients selected floor lower target)
    (reciprocals : Vec Canonical blocks.length) (coordinates : SquareMatrix Canonical word.length)
    (values : Vec Canonical word.length) where
  /-- The physically outside-only partial inverse at the same late index. -/
  inverse : SquareMatrix Canonical word.length
  /-- The observed original inverse acting on the actual observed late window. -/
  extracted : Vec Canonical word.length
  /-- The same physically projected recovered coefficient vector. -/
  recovered : Vec Canonical word.length
  /-- The original finite search over this same observed late window, computed once. -/
  search : Option (Fin word.length)
  /-- Defining equalities for the partial inverse, extracted/recovered vectors, and search result. -/
  laws : RecoveryActionLaws request reciprocals coordinates values inverse extracted recovered search

namespace RecoveryAction

/-- Every inverse coefficient uses the same original tags, orders and retained outside reciprocals. -/
theorem inverse_eq {request : Request basis weight gain coefficients selected floor lower target}
    {reciprocals : Vec Canonical blocks.length} {coordinates : SquareMatrix Canonical word.length}
    {values : Vec Canonical word.length}
    (action : RecoveryAction request reciprocals coordinates values) :
    action.inverse = Shift.inversePower (fun tag => reciprocals tag) selected word basis.occurrences
      request.window.start :=
  action.laws.inverse_eq

/-- The first observed action consumes the retained coordinate and late-value caches. -/
theorem extracted_eq {request : Request basis weight gain coefficients selected floor lower target}
    {reciprocals : Vec Canonical blocks.length} {coordinates : SquareMatrix Canonical word.length}
    {values : Vec Canonical word.length}
    (action : RecoveryAction request reciprocals coordinates values) :
    action.extracted = Rectangular.apply coordinates values :=
  action.laws.extracted_eq

/-- The second observed action consumes the retained partial inverse and extracted vector. -/
theorem recovered_eq {request : Request basis weight gain coefficients selected floor lower target}
    {reciprocals : Vec Canonical blocks.length} {coordinates : SquareMatrix Canonical word.length}
    {values : Vec Canonical word.length}
    (action : RecoveryAction request reciprocals coordinates values) :
    action.recovered = Rectangular.apply action.inverse action.extracted :=
  action.laws.recovered_eq

/-- The cached search retains the original increasing window-index order and requested bound. -/
theorem search_eq {request : Request basis weight gain coefficients selected floor lower target}
    {reciprocals : Vec Canonical blocks.length} {coordinates : SquareMatrix Canonical word.length}
    {values : Vec Canonical word.length}
    (action : RecoveryAction request reciprocals coordinates values) :
    action.search = (List.ofFn fun index : Fin word.length => index).find?
      (fun index => decide (target < Norm.Basic.normSq (values index))) :=
  action.laws.search_eq

end RecoveryAction

end Observation

set_option genInjectivity false in
/-- One actual Gaussian observation of the same requested original complete late window.

The root readbacks, coordinate matrix, coefficient vector and late values
are materialized once. Reciprocals are computed only after the original
outside-tag branch succeeds. The retained recovered vector uses the same
partial inverse and the same observed late window.
-/
structure Observation (request : Request basis weight gain coefficients selected floor lower target)
    {scalar : Canonical → K} (reading : GaussianReading weight scalar) where
  /-- Observed physical roots, outside reciprocals, and physical transition matrix. -/
  rootData : Observation.RootData basis selected reading
  /-- Observed coordinate inverse, coefficient vector, and late-window readbacks. -/
  readbacks : Observation.Readbacks request reading
  /-- Partial inverse, extracted/recovered vectors, and late-window threshold search. -/
  action : Observation.RecoveryAction request rootData.reciprocals readbacks.coordinates readbacks.values

namespace Observation

variable {request : Request basis weight gain coefficients selected floor lower target}
variable {scalar : Canonical → K} {reading : GaussianReading weight scalar}

/-- Observe each original source cache once and invert only the selected physical root tags. -/
@[expose] def prepare (request : Request basis weight gain coefficients selected floor lower target)
    {scalar : Canonical → K} (reading : GaussianReading weight scalar) : Observation request reading :=
  let roots := vectorOfFn fun tag => reading.read (point blocks tag)
  let reciprocals := vectorOfFn fun tag => if selected tag = true then Field.inv (roots tag) else 0
  let transition := Shift.transition (fun tag => roots tag) word basis.occurrences
  let coordinates := matrixOfFn fun row column => reading.read (Coordinates basis row column)
  let observedCoefficients := vectorOfFn fun column => reading.read (coefficients column)
  let values := vectorOfFn fun row => reading.read (request.late.values row)
  let inverse := Shift.inversePower (fun tag => reciprocals tag) selected word basis.occurrences request.window.start
  let extracted := Rectangular.apply coordinates values
  let recovered := Rectangular.apply inverse extracted
  let search := (List.ofFn fun index : Fin word.length => index).find?
    (fun index => decide (target < Norm.Basic.normSq (values index)))
  { rootData :=
      { roots, roots_eq := fun tag => vectorOfFn_apply _ tag
        reciprocals, reciprocals_eq := fun tag => vectorOfFn_apply _ tag
        transition, transition_eq := rfl }
    readbacks :=
      { coordinates, coordinates_eq := fun row column => matrixOfFn_apply _ row column
        coefficientValues := observedCoefficients, coefficientValues_eq := fun column => vectorOfFn_apply _ column
        values, values_eq := fun row => vectorOfFn_apply _ row }
    action :=
      { inverse, extracted, recovered, search
        laws := by
          exact
            { inverse_eq := rfl
              extracted_eq := rfl
              recovered_eq := rfl
              search_eq := rfl } } }

/-- The physical transition is an entrywise reading of the same original transition without product assumptions. -/
theorem transition_readback (observed : Observation request reading) (row column : Fin word.length) :
    observed.rootData.transition row column = reading.read (request.budget.transition row column) := by
  rewrite [observed.rootData.transition_eq, request.budget.transition_eq]
  exact (Shift.map_transition_at reading.read reading.mapZero reading.mapOne (point blocks)
    (fun tag => observed.rootData.roots tag) (fun tag => (observed.rootData.roots_eq tag).symm)
    word basis.occurrences row column).symm

/-- The observed first action pays the same retained original row discrepancy coefficients. -/
theorem extraction_bound (observed : Observation request reading) (gainEq : reading.gain = gain)
    (row : Fin word.length) :
    Norm.Basic.normSq (observed.action.extracted row -
      Reading.Power.trajectory observed.rootData.transition observed.readbacks.coefficientValues
        request.window.start row) ≤
        reading.error * request.budget.errors row := by
  have readback : observed.action.extracted row = sumFin (fun column => reading.read (Coordinates basis row column) *
      reading.read (request.late.values column)) := by
    rewrite [observed.action.extracted_eq, Rectangular.apply_at]
    apply sumFin_congr
    intro column
    rewrite [observed.readbacks.coordinates_eq, observed.readbacks.values_eq]
    rfl
  rewrite [readback]
  exact request.output_bound reading gainEq observed.rootData.transition observed.transition_readback
    observed.readbacks.coefficientValues observed.readbacks.coefficientValues_eq row

/-- Every selected physical root is nonzero by its paid original outside floor. -/
theorem root_nonzero (observed : Observation request reading)
    (outside : ∀ tag, selected tag = true → floor ≤ Norm.Basic.normSq (observed.rootData.roots tag))
    (tag : Fin blocks.length) (chosen : selected tag = true) : observed.rootData.roots tag ≠ 0 := by
  intro zero
  have positive := ((by decide : (0 : Rational) < 1).trans request.window.floorAboveOne).trans_le (outside tag chosen)
  rewrite [zero, Norm.Basic.normSq_zero] at positive
  exact (lt_irrefl (0 : Rational)) positive

/-- The actual partial inverse recovers precisely the same original outside-coordinate projector. -/
theorem inverse_apply (observed : Observation request reading)
    (outside : ∀ tag, selected tag = true → floor ≤ Norm.Basic.normSq (observed.rootData.roots tag)) :
    Rectangular.apply observed.action.inverse
      (Reading.Power.trajectory observed.rootData.transition observed.readbacks.coefficientValues
        request.window.start) =
        Rectangular.apply (Shift.projection selected word) observed.readbacks.coefficientValues := by
  rewrite [observed.action.inverse_eq, observed.rootData.transition_eq]
  apply Shift.inversePower_apply
  intro column chosen
  rewrite [observed.rootData.reciprocals_eq, ite_eq_left chosen]
  rewrite [← Field.inv_eq]
  exact Canonical.inv_mul_cancel _ (observed.root_nonzero outside _ chosen)

/-- Every physically outside-only inverse entry meets the original request's computed common bound. -/
theorem inverse_bound (observed : Observation request reading)
    (outside : ∀ tag, selected tag = true → floor ≤ Norm.Basic.normSq (observed.rootData.roots tag))
    (row column : Fin word.length) :
    Norm.Basic.normSq (observed.action.inverse row column) ≤ request.window.inverseWidth ^ 2 := by
  rewrite [observed.action.inverse_eq]
  exact Shift.inversePower_bound word request.window.inverse (fun tag => observed.rootData.roots tag)
    (fun tag => observed.rootData.reciprocals tag) selected basis.occurrences
    (fun tag chosen => (observed.rootData.reciprocals_eq tag).trans (ite_eq_left chosen)) outside request.window.start
    request.window.start_eq.symm.le row column

/-- The actual recovered coefficient differs from its physical outside projection by the paid row errors. -/
theorem recovery_bound (observed : Observation request reading) (gainEq : reading.gain = gain)
    (outside : ∀ tag, selected tag = true → floor ≤ Norm.Basic.normSq (observed.rootData.roots tag))
    (row : Fin word.length) :
    Norm.Basic.normSq (observed.action.recovered row -
      Rectangular.apply (Shift.projection selected word) observed.readbacks.coefficientValues row) ≤
        reading.error * (request.weights.factor * request.window.inverseWidth ^ 2 * request.budget.errorTotal) := by
  let model := Reading.Power.trajectory observed.rootData.transition observed.readbacks.coefficientValues
    request.window.start
  have identity : observed.action.recovered row -
      Rectangular.apply (Shift.projection selected word) observed.readbacks.coefficientValues row =
        sumFin (fun column => observed.action.inverse row column * (observed.action.extracted column - model column)) :=
    by
      rewrite [observed.action.recovered_eq, ← observed.inverse_apply outside, Rectangular.apply_at,
        Rectangular.apply_at, ← sumFin_sub]
      apply sumFin_congr
      intro column
      ring1
  rewrite [identity]
  have bounded := Norm.normSq_sumFin_mul_le (fun column => observed.action.inverse row column)
    (fun column => observed.action.extracted column - model column) (fun _ => request.window.inverseWidth ^ 2)
    (fun column => reading.error * request.budget.errors column)
    (observed.inverse_bound outside row) (observed.extraction_bound gainEq)
  apply bounded.trans_eq
  rewrite [← request.weights.factor_eq]
  calc
    _ = request.weights.factor * sumFin (fun column =>
        (request.window.inverseWidth ^ 2 * reading.error) * request.budget.errors column) :=
      congrArg (request.weights.factor * ·) (sumFin_congr fun _ => by ring1)
    _ = _ := by rewrite [sumFin_mul_left, request.budget.errorTotal_eq]; ring1

/-- A small actual complete window bounds the same physically recovered vector with its source-fixed amplification. -/
theorem small_window_bound (observed : Observation request reading) (gainEq : reading.gain = gain)
    (outside : ∀ tag, selected tag = true → floor ≤ Norm.Basic.normSq (observed.rootData.roots tag))
    (small : ∀ column, Norm.Basic.normSq (observed.readbacks.values column) ≤ target) (row : Fin word.length) :
    Norm.Basic.normSq (observed.action.recovered row) ≤
      request.window.inverseWidth ^ 2 * request.weights.amplification * target := by
  have coordinatesBound (index column : Fin word.length) :
      Norm.Basic.normSq (observed.readbacks.coordinates index column) ≤
        gain * request.weights.coordinateWeights index column := by
    rewrite [observed.readbacks.coordinates_eq, request.weights.coordinateWeights_eq, ← gainEq]
    exact reading.gainBound _
  have extractedBound (index : Fin word.length) : Norm.Basic.normSq (observed.action.extracted index) ≤
      request.weights.factor *
        sumFin (fun column => gain * request.weights.coordinateWeights index column * target) := by
    rewrite [observed.action.extracted_eq, Rectangular.apply_at, request.weights.factor_eq]
    exact Norm.normSq_sumFin_mul_le _ _ _ _ (coordinatesBound index) small
  rewrite [observed.action.recovered_eq, Rectangular.apply_at]
  have bounded := Norm.normSq_sumFin_mul_le (fun index => observed.action.inverse row index)
    (fun index => observed.action.extracted index) (fun _ => request.window.inverseWidth ^ 2)
    (fun index => request.weights.factor *
      sumFin (fun column => gain * request.weights.coordinateWeights index column * target))
    (observed.inverse_bound outside row) extractedBound
  apply bounded.trans_eq
  rewrite [← request.weights.factor_eq]
  have rowSum (index : Fin word.length) :
      sumFin (fun column => gain * request.weights.coordinateWeights index column * target) =
        (gain * target) * sumFin (fun column => request.weights.coordinateWeights index column) := by
    calc
      _ = sumFin (fun column => (gain * target) * request.weights.coordinateWeights index column) :=
        sumFin_congr fun _ => by ring1
      _ = _ := sumFin_mul_left _ _
  calc
    _ = request.weights.factor * sumFin (fun index =>
        (request.window.inverseWidth ^ 2 * request.weights.factor * gain * target) *
          sumFin (fun column => request.weights.coordinateWeights index column)) := by
      apply congrArg (request.weights.factor * ·)
      apply sumFin_congr
      intro index
      rewrite [rowSum]
      ring1
    _ = _ := by
      have ampEq : request.weights.factor * (request.weights.factor * gain * request.weights.coordinateTotal) =
          request.weights.amplification := by
        rewrite [request.weights.amplification_eq]
        ring1
      calc
        request.weights.factor * sumFin (fun index =>
            (request.window.inverseWidth ^ 2 * request.weights.factor * gain * target) *
              sumFin (fun column => request.weights.coordinateWeights index column)) =
            request.window.inverseWidth ^ 2 *
              (request.weights.factor * (request.weights.factor * gain * request.weights.coordinateTotal)) *
                target := by
          rewrite [sumFin_mul_left, ← request.weights.coordinateTotal_eq]
          ring1
        _ = request.window.inverseWidth ^ 2 * request.weights.amplification * target :=
          congrArg (fun a => request.window.inverseWidth ^ 2 * a * target) ampEq

/-- If the same complete late window is small, every queried outside coefficient falls below its physical threshold.

The result concerns the actual Gaussian coefficient value. It does not
identify a formally zero coefficient or assert a faithful reading of the
original coefficient ring.
-/
theorem coefficient_small (observed : Observation request reading) (gainEq : reading.gain = gain)
    (outside : ∀ tag, selected tag = true → floor ≤ Norm.Basic.normSq (observed.rootData.roots tag))
    (paid : reading.error ≤ request.tolerance)
    (small : ∀ column, Norm.Basic.normSq (observed.readbacks.values column) ≤ target)
    (column : Fin word.length) (chosen : selected (word[column.val]'column.isLt) = true) :
    Norm.Basic.normSq (observed.readbacks.coefficientValues column) < lower := by
  have first := (observed.small_window_bound gainEq outside small column).trans_lt request.inverse_margin
  have second := (observed.recovery_bound gainEq outside column).trans_lt (request.error_margin reading.error paid)
  rewrite [Shift.projection_apply, ite_eq_left chosen] at second
  have identity : observed.readbacks.coefficientValues column = observed.action.recovered column -
      (observed.action.recovered column - observed.readbacks.coefficientValues column) := by ring1
  have estimate := Norm.Bounds.normSq_sub_le_two (observed.action.recovered column)
    (observed.action.recovered column - observed.readbacks.coefficientValues column)
  have smallSum := Arithmetic.add_lt_add_direct first second
  have strict := Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 2) smallSum
  have halfLess : lower / 2 < lower := by
    have halfPositive := Field.div_pos_direct request.window.lowerPositive (by decide : (0 : Rational) < 2)
    have moved := Arithmetic.add_lt_add_left_direct halfPositive (lower / 2)
    exact (show lower / 2 = lower / 2 + 0 by ring1).trans_lt
      (moved.trans_eq (show lower / 2 + lower / 2 = lower from by
        rewrite [Fraction.Field.div_eq_mul_inv_direct]
        calc
          _ = lower * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) := by ring1
          _ = lower * 1 := congrArg (lower * ·) (by decide)
          _ = lower := mul_one _))
  have desired : 2 * (lower / 8 + lower / 8) < lower :=
    (show 2 * (lower / 8 + lower / 8) = lower / 2 from by
      rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      calc
        _ = lower * (2 * ((8 : Rational)⁻¹ + (8 : Rational)⁻¹)) := by ring1
        _ = _ := congrArg (lower * ·) (by decide)).trans_lt halfLess
  rewrite [identity]
  exact estimate.trans_lt (strict.trans desired)

set_option genInjectivity false in
/-- The actual finite-window search either exhibits a large reading or retains the physical threshold failure.

Inconclusivity concerns the same observed coefficient only. It establishes
neither formal coefficient vanishing nor impossibility of another large
reading or of a different finite request.
-/
inductive Outcome (observed : Observation request reading) (column : Fin word.length) where
  /-- A retained original late-window coordinate exceeds the requested physical bound. -/
  | obstruction (index : Fin word.length) (exceeds : target < Norm.Basic.normSq (observed.readbacks.values index))
  /-- This complete observed window is small and the queried physical coefficient falls below its threshold. -/
  | inconclusive (small : ∀ index, Norm.Basic.normSq (observed.readbacks.values index) ≤ target)
      (coefficientSmall : Norm.Basic.normSq (observed.readbacks.coefficientValues column) < lower)

/-- Search the same retained complete late window and certify the exact obstruction or inconclusive outcome.

Only the original finite list search is used. Rejection supplies a bound
at every retained window index; the paid recovery theorem then supplies
the physical coefficient threshold failure.
-/
@[expose] def check (observed : Observation request reading) (gainEq : reading.gain = gain)
    (outside : ∀ tag, selected tag = true → floor ≤ Norm.Basic.normSq (observed.rootData.roots tag))
    (paid : reading.error ≤ request.tolerance) (column : Fin word.length)
    (chosen : selected (word[column.val]'column.isLt) = true) : Outcome observed column := by
  let indices := List.ofFn fun index : Fin word.length => index
  let accepts := fun index : Fin word.length => decide (target < Norm.Basic.normSq (observed.readbacks.values index))
  match result : observed.action.search with
  | some index =>
      have found : indices.find? accepts = some index := observed.action.search_eq.symm.trans result
      have accepted : accepts index = true := Search.find?_eq_some_accepts_certificate found
      exact .obstruction index (of_decide_eq_true accepted)
  | none =>
      have found : indices.find? accepts = none := observed.action.search_eq.symm.trans result
      have small (index : Fin word.length) : Norm.Basic.normSq (observed.readbacks.values index) ≤ target := by
        have rejected := Search.find?_eq_none.mp found index
          (OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩)
        have notLarge : ¬ target < Norm.Basic.normSq (observed.readbacks.values index) := of_decide_eq_false rejected
        exact le_of_not_gt notLarge
      exact .inconclusive small (observed.coefficient_small gainEq outside paid small column chosen)

/-- A genuine positive same-reading coefficient bound forces an actual large coordinate in the requested late window.

The evidence concerns the physical Gaussian reading of the queried
coefficient. Formal nonzeroness is deliberately insufficient. The returned
bounded index belongs to the same already observed complete late window.
-/
@[expose] def obstruction (observed : Observation request reading) (gainEq : reading.gain = gain)
    (outside : ∀ tag, selected tag = true → floor ≤ Norm.Basic.normSq (observed.rootData.roots tag))
    (paid : reading.error ≤ request.tolerance) (column : Fin word.length)
    (chosen : selected (word[column.val]'column.isLt) = true)
    (coefficientBound : lower ≤ Norm.Basic.normSq (observed.readbacks.coefficientValues column)) :
    {index : Fin word.length // target < Norm.Basic.normSq (observed.readbacks.values index)} :=
  match observed.check gainEq outside paid column chosen with
  | .obstruction index exceeds => ⟨index, exceeds⟩
  | .inconclusive _ small => False.elim ((not_lt_of_ge coefficientBound) small)

end Observation

end Purelib.Polynomial.Recurrence.Mode.Hermite.Recovery

end
