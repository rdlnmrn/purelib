module

public import Purelib.RationalFunctions.Curve.Logarithm.Reversal
public import Purelib.RationalFunctions.Ascending.Rational.Bounds.Interval
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reparameterization
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Stationary
import Purelib.RationalFunctions.Curve.Logarithm.Parameterization.Monotone
import Purelib.RationalFunctions.Ascending.Rational.Substitution
import Purelib.Data.Rat.Interval.Bounds
import Purelib.Polynomial.Ascending.Rational.Dense
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Reduced parameter maps for original turning cells

The original cell's range and denominator domain construct one finite reduction
and a positive floor for its reduced denominator on the unit interval.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Cell

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.RationalFunctions.Ascending.Rational.Basic
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Algebra.Quadratic (Pair)

/-- The actual cleared Horner denominator reads the corresponding power of the map denominator.

The exponent counts the original coefficient table, including trailing zero
coefficients. This preserves differing coordinate table lengths.
-/
theorem substitution_denominator (map : RationalPolynomial) (time : Rational) :
    ∀ coefficients : List Rational,
      Evaluation.scalarEval time (RationalPolynomial.Substitution.coefficients map coefficients).denominator =
        Evaluation.scalarEval time map.denominator ^ coefficients.length
  | [] => by
    change 1 + time * 0 = 1
    ring1
  | coefficient :: remaining => by
    change Evaluation.scalarEval time (Basic.mul map.denominator
      (RationalPolynomial.Substitution.coefficients map remaining).denominator) = _
    rewrite [Evaluation.scalarEval_mul, substitution_denominator map time remaining, List.length_cons, pow_succ]
    ring1

variable {curve : RationalCurve} {differential : Differential curve} {source target : BranchAt curve}

/-- The closed unit interval of the original parameter map. -/
@[expose] def unitBounds : Rat.Interval.Bounds := ⟨0, 1, by decide⟩

/-- Construct the original cell map's reduced denominator floor on its unit interval.

The original range bounds the same quotient. The retained Euclidean result
and its clearance refer to the original map's numerator and denominator.
-/
def parameterFloor (cell : Cell differential source target) :
    RationalPolynomial.ReducedFloor (map cell) unitBounds (max (source.time ^ 2) (target.time ^ 2)) :=
  (map cell).reducedFloor unitBounds (max (source.time ^ 2) (target.time ^ 2))
    (fun time inside => (parameterization cell).defined time inside.1 inside.2)
    (fun time inside => Purelib.Geometry.Rational.Box.sq_le_endpoint_max
      ((parameterization cell).range time inside.1 inside.2).1
      ((parameterization cell).range time inside.1 inside.2).2)

/-- Convert the retained reduced factors to the original ascending rational-map representation.

The conversion reverses each retained dense coefficient table; it does not
repeat the Euclidean reduction or alter either factor.
-/
def reducedMap (cell : Cell differential source target)
    (floor : RationalPolynomial.ReducedFloor (map cell) unitBounds
      (max (source.time ^ 2) (target.time ^ 2))) : RationalPolynomial :=
  ⟨Dense.fromDense floor.result.pFactor, Dense.fromDense floor.result.qFactor⟩

/-- The retained reduced map is defined at every point of the original unit cell. -/
theorem reducedMap_defined (cell : Cell differential source target)
    (floor : RationalPolynomial.ReducedFloor (map cell) unitBounds
      (max (source.time ^ 2) (target.time ^ 2))) (time : Rational) (inside : unitBounds.Contains time) :
    (reducedMap cell floor).Defined (Gaussian.Cast.Path.ofCoordinate time) := by
  apply RationalPolynomial.defined_scalar
  change Evaluation.scalarEval time (Dense.fromDense floor.result.qFactor) ≠ 0
  rewrite [Dense.fromDense_eval, floor.result_original]
  exact (map cell).reduced_denominator_ne time ((parameterization cell).defined time inside.1 inside.2)

/-- The retained reduced map reads the same original cell map throughout the unit cell. -/
theorem reducedMap_eval (cell : Cell differential source target)
    (floor : RationalPolynomial.ReducedFloor (map cell) unitBounds
      (max (source.time ^ 2) (target.time ^ 2))) (time : Rational) (inside : unitBounds.Contains time) :
    (reducedMap cell floor).eval (Gaussian.Cast.Path.ofCoordinate time) =
      (map cell).eval (Gaussian.Cast.Path.ofCoordinate time) := by
  have nonzero : Evaluation.scalarEval time (Dense.fromDense floor.result.qFactor) ≠ 0 := by
    rewrite [Dense.fromDense_eval, floor.result_original]
    exact (map cell).reduced_denominator_ne time ((parameterization cell).defined time inside.1 inside.2)
  change (reducedMap cell floor).eval (⟨time, 0⟩ : Gaussian.Basic.Canonical) = _
  rewrite [RationalPolynomial.eval_scalar _ time nonzero]
  change (⟨Evaluation.scalarEval time (Dense.fromDense floor.result.pFactor) /
    Evaluation.scalarEval time (Dense.fromDense floor.result.qFactor), 0⟩ : Gaussian.Basic.Canonical) = _
  rewrite [Dense.fromDense_eval, Dense.fromDense_eval]
  exact (floor.readback time inside).symm

/-- Substitute the retained reduced map into both actual prepared edge coordinate tables.

The two cleared Horner results share the supplied original cell, preparation
and reduction. Their original denominators are kept separately, including when
the coordinate tables have different lengths.
-/
def edgeSubstitutions {start stop : Rational} (prepared : Turning.Prepared curve start stop)
    (cell : Cell prepared.differential source target)
    (floor : RationalPolynomial.ReducedFloor (map cell) unitBounds
      (max (source.time ^ 2) (target.time ^ 2))) : RationalPolynomial × RationalPolynomial :=
  let reduced := reducedMap cell floor
  (RationalPolynomial.Substitution.coefficients reduced (Dense.fromDense prepared.edge.realPart).coefficients,
    RationalPolynomial.Substitution.coefficients reduced (Dense.fromDense prepared.edge.imagPart).coefficients)

/-- The first retained substitution reads the original prepared real edge at the reduced map reading. -/
theorem edgeSubstitutions_real {start stop : Rational} (prepared : Turning.Prepared curve start stop)
    (cell : Cell prepared.differential source target)
    (floor : RationalPolynomial.ReducedFloor (map cell) unitBounds
      (max (source.time ^ 2) (target.time ^ 2))) (time : Rational) (inside : unitBounds.Contains time) :
    (edgeSubstitutions prepared cell floor).1.eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨prepared.edge.realPart.eval (floor.result.pFactor.eval time / floor.result.qFactor.eval time), 0⟩ :
        Gaussian.Basic.Canonical) := by
  change (RationalPolynomial.Substitution.coefficients (reducedMap cell floor)
    (Dense.fromDense prepared.edge.realPart).coefficients).eval _ = _
  rewrite [RationalPolynomial.Substitution.coefficients_eval _ _ (reducedMap_defined cell floor time inside),
    reducedMap_eval cell floor time inside, floor.readback time inside]
  change GaussianEvaluation.eval (Dense.fromDense prepared.edge.realPart) _ = _
  have scalar := GaussianEvaluation.eval_scalar (floor.result.pFactor.eval time / floor.result.qFactor.eval time)
    (Dense.fromDense prepared.edge.realPart)
  change GaussianEvaluation.eval (Dense.fromDense prepared.edge.realPart)
    (⟨floor.result.pFactor.eval time / floor.result.qFactor.eval time, 0⟩ : Gaussian.Basic.Canonical) =
    (⟨Evaluation.scalarEval _ (Dense.fromDense prepared.edge.realPart), 0⟩ : Gaussian.Basic.Canonical) at scalar
  rewrite [scalar, Dense.fromDense_eval]
  rfl

/-- The second retained substitution reads the original prepared imaginary edge at the same reduced map reading. -/
theorem edgeSubstitutions_imag {start stop : Rational} (prepared : Turning.Prepared curve start stop)
    (cell : Cell prepared.differential source target)
    (floor : RationalPolynomial.ReducedFloor (map cell) unitBounds
      (max (source.time ^ 2) (target.time ^ 2))) (time : Rational) (inside : unitBounds.Contains time) :
    (edgeSubstitutions prepared cell floor).2.eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨prepared.edge.imagPart.eval (floor.result.pFactor.eval time / floor.result.qFactor.eval time), 0⟩ :
        Gaussian.Basic.Canonical) := by
  change (RationalPolynomial.Substitution.coefficients (reducedMap cell floor)
    (Dense.fromDense prepared.edge.imagPart).coefficients).eval _ = _
  rewrite [RationalPolynomial.Substitution.coefficients_eval _ _ (reducedMap_defined cell floor time inside),
    reducedMap_eval cell floor time inside, floor.readback time inside]
  change GaussianEvaluation.eval (Dense.fromDense prepared.edge.imagPart) _ = _
  have scalar := GaussianEvaluation.eval_scalar (floor.result.pFactor.eval time / floor.result.qFactor.eval time)
    (Dense.fromDense prepared.edge.imagPart)
  change GaussianEvaluation.eval (Dense.fromDense prepared.edge.imagPart)
    (⟨floor.result.pFactor.eval time / floor.result.qFactor.eval time, 0⟩ : Gaussian.Basic.Canonical) =
    (⟨Evaluation.scalarEval _ (Dense.fromDense prepared.edge.imagPart), 0⟩ : Gaussian.Basic.Canonical) at scalar
  rewrite [scalar, Dense.fromDense_eval]
  rfl

/-- The actual product of the two retained substitution denominator tables. -/
def commonDenominator (tables : RationalPolynomial × RationalPolynomial) : Basic.CoefficientPolynomial :=
  Basic.mul tables.1.denominator tables.2.denominator

/-- Construct an edge from two substitution tables and a supplied common table.

Each coordinate numerator is multiplied by the other substitution denominator
and the supplied table. When that table is their denominator product, the
edge is cleared by its square. Its parameter interval is the unit cell.
-/
def clearedEdge (tables : RationalPolynomial × RationalPolynomial) (common : Basic.CoefficientPolynomial) :
    PolynomialEdge :=
  ⟨Dense.toDense (Basic.mul (Basic.mul tables.1.numerator tables.2.denominator) common),
    Dense.toDense (Basic.mul (Basic.mul tables.2.numerator tables.1.denominator) common), 0, 1⟩

set_option genInjectivity false in
/-- Retain one original reduction, both substitutions, and their common-cleared edge.

Every cache is bound to the same original cell and prepared edge. The floor is
supplied by the caller so its original Euclidean factors and clearance remain
available alongside the resulting edge.
-/
structure Clearing {start stop : Rational} (prepared : Turning.Prepared curve start stop)
    (cell : Cell prepared.differential source target)
    (floor : RationalPolynomial.ReducedFloor (map cell) unitBounds
      (max (source.time ^ 2) (target.time ^ 2))) where
  /-- The two retained original-coordinate substitutions. -/
  tables : RationalPolynomial × RationalPolynomial
  /-- Both substitutions use the same original preparation and reduced map. -/
  tables_original : tables = edgeSubstitutions prepared cell floor
  /-- The retained actual common denominator. -/
  denominator : Basic.CoefficientPolynomial
  /-- The denominator is the product of the retained substitution denominators. -/
  denominator_original : denominator = commonDenominator tables
  /-- The original coordinate substitutions cleared on the unit interval. -/
  edge : PolynomialEdge
  /-- The retained edge is constructed from the same substitution tables. -/
  edge_original : edge = clearedEdge tables denominator

constructive_injectivity Clearing

/-- Compute the original coordinate substitutions once and retain their common clearing. -/
def Clearing.prepare {start stop : Rational} (prepared : Turning.Prepared curve start stop)
    (cell : Cell prepared.differential source target)
    (floor : RationalPolynomial.ReducedFloor (map cell) unitBounds
      (max (source.time ^ 2) (target.time ^ 2))) : Clearing prepared cell floor :=
  let tables := edgeSubstitutions prepared cell floor
  let denominator := commonDenominator tables
  ⟨tables, rfl, denominator, rfl, clearedEdge tables denominator, rfl⟩

/-- The retained cleared edge starts at the original unit-cell parameter zero. -/
theorem Clearing.edge_start {start stop : Rational} {prepared : Turning.Prepared curve start stop}
    {cell : Cell prepared.differential source target}
    {floor : RationalPolynomial.ReducedFloor (map cell) unitBounds
      (max (source.time ^ 2) (target.time ^ 2))} (clearing : Clearing prepared cell floor) :
    clearing.edge.start = 0 := by
  rw [clearing.edge_original]
  rfl

/-- The retained cleared edge ends at the original unit-cell parameter one. -/
theorem Clearing.edge_stop {start stop : Rational} {prepared : Turning.Prepared curve start stop}
    {cell : Cell prepared.differential source target}
    {floor : RationalPolynomial.ReducedFloor (map cell) unitBounds
      (max (source.time ^ 2) (target.time ^ 2))} (clearing : Clearing prepared cell floor) :
    clearing.edge.stop = 1 := by
  rw [clearing.edge_original]
  rfl

/-- The actual common denominator is the product of the two genuine reduced-denominator powers. -/
theorem Clearing.denominator_eval {start stop : Rational} {prepared : Turning.Prepared curve start stop}
    {cell : Cell prepared.differential source target}
    {floor : RationalPolynomial.ReducedFloor (map cell) unitBounds
      (max (source.time ^ 2) (target.time ^ 2))} (clearing : Clearing prepared cell floor) (time : Rational) :
    Evaluation.scalarEval time clearing.denominator =
      floor.result.qFactor.eval time ^ (Dense.fromDense prepared.edge.realPart).coefficients.length *
        floor.result.qFactor.eval time ^ (Dense.fromDense prepared.edge.imagPart).coefficients.length := by
  rewrite [clearing.denominator_original, commonDenominator, Evaluation.scalarEval_mul, clearing.tables_original]
  change Evaluation.scalarEval time (RationalPolynomial.Substitution.coefficients (reducedMap cell floor)
      (Dense.fromDense prepared.edge.realPart).coefficients).denominator *
    Evaluation.scalarEval time (RationalPolynomial.Substitution.coefficients (reducedMap cell floor)
      (Dense.fromDense prepared.edge.imagPart).coefficients).denominator = _
  rewrite [substitution_denominator, substitution_denominator]
  change Evaluation.scalarEval time (Dense.fromDense floor.result.qFactor) ^ _ *
    Evaluation.scalarEval time (Dense.fromDense floor.result.qFactor) ^ _ = _
  rewrite [Dense.fromDense_eval]
  rfl

/-- A positive bound for the square of the same retained common denominator. -/
def Clearing.floorBound {start stop : Rational} {prepared : Turning.Prepared curve start stop}
    {cell : Cell prepared.differential source target}
    {floor : RationalPolynomial.ReducedFloor (map cell) unitBounds
      (max (source.time ^ 2) (target.time ^ 2))} (_clearing : Clearing prepared cell floor) : Rational :=
  floor.floor ^ (Dense.fromDense prepared.edge.realPart).coefficients.length *
    floor.floor ^ (Dense.fromDense prepared.edge.imagPart).coefficients.length

/-- The finite bound derived from the retained reduced floor is strictly positive. -/
theorem Clearing.floorBound_positive {start stop : Rational} {prepared : Turning.Prepared curve start stop}
    {cell : Cell prepared.differential source target}
    {floor : RationalPolynomial.ReducedFloor (map cell) unitBounds
      (max (source.time ^ 2) (target.time ^ 2))} (clearing : Clearing prepared cell floor) :
    0 < clearing.floorBound := by
  exact Arithmetic.mul_pos_direct
    (Arithmetic.pow_pos_direct floor.positive _)
    (Arithmetic.pow_pos_direct floor.positive _)

private theorem square_power (value : Rational) : ∀ exponent : Nat, (value ^ exponent) ^ 2 = (value ^ 2) ^ exponent
  | 0 => by change (1 : Rational) ^ 2 = 1; ring1
  | exponent + 1 => by
    calc
      (value ^ (exponent + 1)) ^ 2 = (value ^ exponent * value) ^ 2 :=
        congrArg (fun x : Rational => x ^ 2) (pow_succ value exponent)
      _ = (value ^ exponent) ^ 2 * value ^ 2 := Rat.Fraction.Field.mul_pow_direct _ _ _
      _ = (value ^ 2) ^ exponent * value ^ 2 := congrArg (fun x : Rational => x * value ^ 2)
        (square_power value exponent)
      _ = (value ^ 2) ^ (exponent + 1) := (pow_succ (value ^ 2) exponent).symm

/-- The retained positive floor bounds the square of the actual common denominator on the whole unit cell. -/
theorem Clearing.floorBound_lower {start stop : Rational} {prepared : Turning.Prepared curve start stop}
    {cell : Cell prepared.differential source target}
    {floor : RationalPolynomial.ReducedFloor (map cell) unitBounds
      (max (source.time ^ 2) (target.time ^ 2))} (clearing : Clearing prepared cell floor)
    (time : Rational) (inside : unitBounds.Contains time) :
    clearing.floorBound ≤ Evaluation.scalarEval time clearing.denominator ^ 2 := by
  rw [clearing.denominator_eval, Rat.Fraction.Field.mul_pow_direct, square_power, square_power]
  exact Arithmetic.mul_le_mul_direct
    (Arithmetic.pow_le_pow_direct floor.positive.le (floor.lower time inside) _)
    (Arithmetic.pow_le_pow_direct floor.positive.le (floor.lower time inside) _)
    (Arithmetic.pow_nonneg_direct floor.positive.le _)
    (Arithmetic.pow_nonneg_direct
      (Arithmetic.sq_nonneg_direct _) _)

/-- The first retained Horner denominator is nonzero on the original unit cell. -/
theorem Clearing.realDenominator_ne {start stop : Rational} {prepared : Turning.Prepared curve start stop}
    {cell : Cell prepared.differential source target}
    {floor : RationalPolynomial.ReducedFloor (map cell) unitBounds
      (max (source.time ^ 2) (target.time ^ 2))} (clearing : Clearing prepared cell floor)
    (time : Rational) (inside : unitBounds.Contains time) :
    Evaluation.scalarEval time clearing.tables.1.denominator ≠ 0 := by
  rw [clearing.tables_original]
  change Evaluation.scalarEval time (RationalPolynomial.Substitution.coefficients (reducedMap cell floor)
    (Dense.fromDense prepared.edge.realPart).coefficients).denominator ≠ 0
  rw [substitution_denominator]
  change Evaluation.scalarEval time (Dense.fromDense floor.result.qFactor) ^ _ ≠ 0
  rw [Dense.fromDense_eval, floor.result_original]
  exact Rat.Fraction.Field.pow_ne_zero_direct _
    ((map cell).reduced_denominator_ne time ((parameterization cell).defined time inside.1 inside.2)) _

/-- The second retained Horner denominator is nonzero on the original unit cell. -/
theorem Clearing.imagDenominator_ne {start stop : Rational} {prepared : Turning.Prepared curve start stop}
    {cell : Cell prepared.differential source target}
    {floor : RationalPolynomial.ReducedFloor (map cell) unitBounds
      (max (source.time ^ 2) (target.time ^ 2))} (clearing : Clearing prepared cell floor)
    (time : Rational) (inside : unitBounds.Contains time) :
    Evaluation.scalarEval time clearing.tables.2.denominator ≠ 0 := by
  rw [clearing.tables_original]
  change Evaluation.scalarEval time (RationalPolynomial.Substitution.coefficients (reducedMap cell floor)
    (Dense.fromDense prepared.edge.imagPart).coefficients).denominator ≠ 0
  rw [substitution_denominator]
  change Evaluation.scalarEval time (Dense.fromDense floor.result.qFactor) ^ _ ≠ 0
  rw [Dense.fromDense_eval, floor.result_original]
  exact Rat.Fraction.Field.pow_ne_zero_direct _
    ((map cell).reduced_denominator_ne time ((parameterization cell).defined time inside.1 inside.2)) _

/-- The retained common-cleared edge is the original prepared edge scaled by its actual denominator square.

The reading is the original cell map's physical parameter. The equality uses
the retained reduced factors and original coordinate substitutions; it does not
assert equality of scans, winding numbers or branches.
-/
theorem Clearing.value {start stop : Rational} {prepared : Turning.Prepared curve start stop}
    {cell : Cell prepared.differential source target}
    {floor : RationalPolynomial.ReducedFloor (map cell) unitBounds
      (max (source.time ^ 2) (target.time ^ 2))} (clearing : Clearing prepared cell floor)
    (parameter time : Rational) (inside : unitBounds.Contains time) :
    Turn.Path.value clearing.edge parameter time =
      Pair.scale (Evaluation.scalarEval time clearing.denominator ^ 2)
        (Turn.Path.value prepared.edge parameter
          ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re) := by
  let reading := floor.result.pFactor.eval time / floor.result.qFactor.eval time
  have realNonzero := clearing.realDenominator_ne time inside
  have imagNonzero := clearing.imagDenominator_ne time inside
  have realReading := edgeSubstitutions_real prepared cell floor time inside
  have imagReading := edgeSubstitutions_imag prepared cell floor time inside
  rw [← clearing.tables_original] at realReading imagReading
  have realScalar := RationalPolynomial.eval_scalar clearing.tables.1 time realNonzero
  have imagScalar := RationalPolynomial.eval_scalar clearing.tables.2 time imagNonzero
  have realQuotient : Evaluation.scalarEval time clearing.tables.1.numerator /
      Evaluation.scalarEval time clearing.tables.1.denominator = prepared.edge.realPart.eval reading := by
    have same := congrArg Gaussian.Basic.re (realScalar.symm.trans realReading)
    exact same
  have imagQuotient : Evaluation.scalarEval time clearing.tables.2.numerator /
      Evaluation.scalarEval time clearing.tables.2.denominator = prepared.edge.imagPart.eval reading := by
    have same := congrArg Gaussian.Basic.re (imagScalar.symm.trans imagReading)
    exact same
  have realNumerator : Evaluation.scalarEval time clearing.tables.1.numerator =
      prepared.edge.realPart.eval reading * Evaluation.scalarEval time clearing.tables.1.denominator := by
    calc
      _ = (Evaluation.scalarEval time clearing.tables.1.numerator /
          Evaluation.scalarEval time clearing.tables.1.denominator) *
            Evaluation.scalarEval time clearing.tables.1.denominator :=
        (Rat.Fraction.Field.div_mul_cancel_of_ne _ _ realNonzero).symm
      _ = _ := congrArg (fun x : Rational => x * Evaluation.scalarEval time clearing.tables.1.denominator)
        realQuotient
  have imagNumerator : Evaluation.scalarEval time clearing.tables.2.numerator =
      prepared.edge.imagPart.eval reading * Evaluation.scalarEval time clearing.tables.2.denominator := by
    calc
      _ = (Evaluation.scalarEval time clearing.tables.2.numerator /
          Evaluation.scalarEval time clearing.tables.2.denominator) *
            Evaluation.scalarEval time clearing.tables.2.denominator :=
        (Rat.Fraction.Field.div_mul_cancel_of_ne _ _ imagNonzero).symm
      _ = _ := congrArg (fun x : Rational => x * Evaluation.scalarEval time clearing.tables.2.denominator)
        imagQuotient
  have originalReading : ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re = reading :=
    congrArg Gaussian.Basic.re (floor.readback time inside)
  rw [originalReading, clearing.edge_original]
  apply Pair.ext
  · change (Dense.toDense (Basic.mul (Basic.mul clearing.tables.1.numerator clearing.tables.2.denominator)
        clearing.denominator)).eval time = _
    rw [Dense.eval, Evaluation.scalarEval_mul, Evaluation.scalarEval_mul, realNumerator,
      clearing.denominator_original, commonDenominator, Evaluation.scalarEval_mul]
    dsimp only [Pair.scale, Turn.Path.value]
    ring1
  · change (Dense.toDense (Basic.mul (Basic.mul clearing.tables.2.numerator clearing.tables.1.denominator)
        clearing.denominator)).eval time = _
    rw [Dense.eval, Evaluation.scalarEval_mul, Evaluation.scalarEval_mul, imagNumerator,
      clearing.denominator_original, commonDenominator, Evaluation.scalarEval_mul]
    dsimp only [Pair.scale, Turn.Path.value]
    ring1

namespace Oriented

/-- A sorted oriented occurrence retains its original parent floor and common-cleared edge. -/
@[expose] def SortedClearing {start stop : Rational} (prepared : Turning.Prepared curve start stop) :
    Oriented prepared.differential source target → Type
  | .inl parent => (floor : RationalPolynomial.ReducedFloor (Cell.map parent) unitBounds
      (max (source.time ^ 2) (target.time ^ 2))) × Clearing prepared parent floor
  | .inr reversed => (floor : RationalPolynomial.ReducedFloor (Cell.map reversed.1) unitBounds
      (max (target.time ^ 2) (source.time ^ 2))) × Clearing prepared reversed.1 floor

/-- Build the sorted clearing from the retained original parent, including for a backward occurrence. -/
def SortedClearing.prepare {start stop : Rational} (prepared : Turning.Prepared curve start stop)
    (cell : Oriented prepared.differential source target) : SortedClearing prepared cell := by
  cases cell with
  | inl parent =>
    let floor := parameterFloor parent
    exact ⟨floor, Clearing.prepare prepared parent floor⟩
  | inr reversed =>
    let floor := parameterFloor reversed.1
    exact ⟨floor, Clearing.prepare prepared reversed.1 floor⟩

/-- Read the same retained common-cleared polynomial edge. -/
def SortedClearing.edge {start stop : Rational} {prepared : Turning.Prepared curve start stop}
    {cell : Oriented prepared.differential source target} (clearing : SortedClearing prepared cell) :
    PolynomialEdge := by
  cases cell with
  | inl _ => exact clearing.2.edge
  | inr _ => exact clearing.2.edge

/-- Read the same retained common denominator table. -/
def SortedClearing.denominator {start stop : Rational} {prepared : Turning.Prepared curve start stop}
    {cell : Oriented prepared.differential source target} (clearing : SortedClearing prepared cell) :
    Basic.CoefficientPolynomial := by
  cases cell with
  | inl _ => exact clearing.2.denominator
  | inr _ => exact clearing.2.denominator

/-- Read the finite positive denominator-square bound from the retained parent floor. -/
def SortedClearing.floorBound {start stop : Rational} {prepared : Turning.Prepared curve start stop}
    {cell : Oriented prepared.differential source target} (clearing : SortedClearing prepared cell) : Rational := by
  cases cell with
  | inl _ => exact clearing.2.floorBound
  | inr _ => exact clearing.2.floorBound

/-- The oriented sorted edge starts at the original unit-cell parameter zero. -/
theorem SortedClearing.edge_start {start stop : Rational} {prepared : Turning.Prepared curve start stop}
    {cell : Oriented prepared.differential source target} (clearing : SortedClearing prepared cell) :
    clearing.edge.start = 0 := by
  cases cell with
  | inl _ => exact clearing.2.edge_start
  | inr _ => exact clearing.2.edge_start

/-- The oriented sorted edge ends at the original unit-cell parameter one. -/
theorem SortedClearing.edge_stop {start stop : Rational} {prepared : Turning.Prepared curve start stop}
    {cell : Oriented prepared.differential source target} (clearing : SortedClearing prepared cell) :
    clearing.edge.stop = 1 := by
  cases cell with
  | inl _ => exact clearing.2.edge_stop
  | inr _ => exact clearing.2.edge_stop

/-- The sorted clearing keeps the strictly positive floor computed from its own parent. -/
theorem SortedClearing.floorBound_positive {start stop : Rational} {prepared : Turning.Prepared curve start stop}
    {cell : Oriented prepared.differential source target} (clearing : SortedClearing prepared cell) :
    0 < clearing.floorBound := by
  cases cell with
  | inl _ => exact clearing.2.floorBound_positive
  | inr _ => exact clearing.2.floorBound_positive

/-- The same positive floor bounds the actual common denominator square on the unit interval. -/
theorem SortedClearing.floorBound_lower {start stop : Rational} {prepared : Turning.Prepared curve start stop}
    {cell : Oriented prepared.differential source target} (clearing : SortedClearing prepared cell)
    (time : Rational) (inside : unitBounds.Contains time) :
    clearing.floorBound ≤ Evaluation.scalarEval time clearing.denominator ^ 2 := by
  cases cell with
  | inl _ => exact clearing.2.floorBound_lower time inside
  | inr _ => exact clearing.2.floorBound_lower time inside

/-- The cleared edge reads the original prepared edge at the oriented cell's actual sorted reading.

A backward occurrence uses its supplied reversal at complementary time; the
retained reversal law identifies that reading with the original parent map.
The scalar is the square of this construction's own common denominator.
-/
theorem SortedClearing.value {start stop : Rational} {prepared : Turning.Prepared curve start stop}
    {cell : Oriented prepared.differential source target} (clearing : SortedClearing prepared cell)
    (parameter time : Rational) (inside : unitBounds.Contains time) :
    Turn.Path.value clearing.edge parameter time =
      Pair.scale (Evaluation.scalarEval time clearing.denominator ^ 2)
        (Turn.Path.value prepared.edge parameter (sortedReading cell time)) := by
  cases cell with
  | inl parent =>
    have same : sortedReading (.inl parent) time =
        ((Cell.map parent).eval (Gaussian.Cast.Path.ofCoordinate time)).re := sortedReading_forward parent time
    rw [same]
    exact clearing.2.value parameter time inside
  | inr reversed =>
    cases reversed with
    | mk parent reverse =>
      have same : sortedReading (.inr ⟨parent, reverse⟩) time =
          ((Cell.map parent).eval (Gaussian.Cast.Path.ofCoordinate time)).re :=
        sortedReading_backward_parent parent reverse time inside.1 inside.2
      rw [same]
      exact clearing.2.value parameter time inside

/-- The sorted reading stays in the original occurrence's physical interval. -/
theorem sortedReading_inside (cell : Oriented differential source target)
    (time : Rational) (inside : unitBounds.Contains time) :
    (physicalInterval cell).Contains (sortedReading cell time) := by
  cases cell with
  | inl parent =>
    exact (Cell.parameterization parent).range time inside.1 inside.2
  | inr reversed =>
    rcases reversed with ⟨parent, reverse⟩
    have same : sortedReading (.inr ⟨parent, reverse⟩) time =
        ((Cell.map parent).eval (Gaussian.Cast.Path.ofCoordinate time)).re :=
      sortedReading_backward_parent parent reverse time inside.1 inside.2
    rw [same]
    exact (Cell.parameterization parent).range time inside.1 inside.2

/-- The sorted reading starts at the original physical interval's lower endpoint. -/
theorem sortedReading_first (cell : Oriented differential source target) :
    sortedReading cell 0 = (physicalInterval cell).lower := by
  cases cell with
  | inl parent => exact congrArg Gaussian.Basic.re (Cell.parameterization parent).first
  | inr reversed =>
    rcases reversed with ⟨parent, reverse⟩
    have same : sortedReading (.inr ⟨parent, reverse⟩) 0 =
        ((Cell.map parent).eval (Gaussian.Cast.Path.ofCoordinate 0)).re :=
      sortedReading_backward_parent parent reverse 0 (by decide) (by decide)
    exact same.trans (congrArg Gaussian.Basic.re (Cell.parameterization parent).first)

/-- The sorted reading ends at the original physical interval's upper endpoint. -/
theorem sortedReading_last (cell : Oriented differential source target) :
    sortedReading cell 1 = (physicalInterval cell).upper := by
  cases cell with
  | inl parent => exact congrArg Gaussian.Basic.re (Cell.parameterization parent).last
  | inr reversed =>
    rcases reversed with ⟨parent, reverse⟩
    have same : sortedReading (.inr ⟨parent, reverse⟩) 1 =
        ((Cell.map parent).eval (Gaussian.Cast.Path.ofCoordinate 1)).re :=
      sortedReading_backward_parent parent reverse 1 (by decide) (by decide)
    exact same.trans (congrArg Gaussian.Basic.re (Cell.parameterization parent).last)

/-- The original sorted reading is nondecreasing on the unit interval. -/
theorem sortedReading_monotone (cell : Oriented differential source target)
    (first last : Rational) (firstInside : unitBounds.Contains first) (lastInside : unitBounds.Contains last)
    (ordered : first ≤ last) : sortedReading cell first ≤ sortedReading cell last := by
  cases cell with
  | inl parent =>
    exact Parameterization.monotone (Cell.parameterization parent)
      firstInside.1 firstInside.2 lastInside.1 lastInside.2 ordered
  | inr reversed =>
    rcases reversed with ⟨parent, reverse⟩
    have firstSame : sortedReading (.inr ⟨parent, reverse⟩) first =
        ((Cell.map parent).eval (Gaussian.Cast.Path.ofCoordinate first)).re :=
      sortedReading_backward_parent parent reverse first firstInside.1 firstInside.2
    have lastSame : sortedReading (.inr ⟨parent, reverse⟩) last =
        ((Cell.map parent).eval (Gaussian.Cast.Path.ofCoordinate last)).re :=
      sortedReading_backward_parent parent reverse last lastInside.1 lastInside.2
    rw [firstSame, lastSame]
    exact Parameterization.monotone (Cell.parameterization parent)
      firstInside.1 firstInside.2 lastInside.1 lastInside.2 ordered

/-- Closed bounds with the same endpoints are equal. -/
private theorem bounds_eq (first second : Rat.Interval.Bounds)
    (lower : first.lower = second.lower) (upper : first.upper = second.upper) : first = second := by
  cases first
  cases second
  exact (Rat.Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr ⟨lower, upper⟩

/-- Every comparison of the original sorted restriction retains its physical interval. -/
theorem coverComparison_interval {start stop parameter : Rational} (prepared : Turning.Prepared curve start stop)
    (cell : Oriented prepared.differential source target)
    (comparison : Turn.Path.Winding.Comparison (coverEdge prepared cell) parameter) :
    comparison.interval = physicalInterval cell := by
  apply bounds_eq
  · cases cell <;> exact comparison.start_eq
  · cases cell <;> exact comparison.stop_eq

/-- Every comparison of the retained mapped edge has its actual unit interval. -/
theorem SortedClearing.comparison_interval {start stop parameter : Rational}
    {prepared : Turning.Prepared curve start stop} {cell : Oriented prepared.differential source target}
    (clearing : SortedClearing prepared cell) (comparison : Turn.Path.Winding.Comparison clearing.edge parameter) :
    comparison.interval = unitBounds := by
  apply bounds_eq
  · exact comparison.start_eq.trans clearing.edge_start
  · exact comparison.stop_eq.trans clearing.edge_stop

/-- The sorted restriction and its original prepared edge have the same coordinate values. -/
theorem coverEdge_value {start stop : Rational} (prepared : Turning.Prepared curve start stop)
    (cell : Oriented prepared.differential source target) (parameter time : Rational) :
    Turn.Path.value (coverEdge prepared cell) parameter time = Turn.Path.value prepared.edge parameter time := by
  cases cell <;> rfl

/-- The original positive denominator-square scale is positive across the unit cell. -/
theorem SortedClearing.scale_positive {start stop : Rational} {prepared : Turning.Prepared curve start stop}
    {cell : Oriented prepared.differential source target} (clearing : SortedClearing prepared cell)
    (time : Rational) (inside : unitBounds.Contains time) :
    0 < Evaluation.scalarEval time clearing.denominator ^ 2 :=
  clearing.floorBound_positive.trans_le (clearing.floorBound_lower time inside)

/-- Transfer the original physical pair clearance to the retained mapped unit edge.

The resulting bound uses the same original clearance and the square of the
retained denominator-square floor; the mapped coordinate tables are unchanged.
-/
def SortedClearing.clearance {start stop : Rational} {prepared : Turning.Prepared curve start stop}
    {cell : Oriented prepared.differential source target} (clearing : SortedClearing prepared cell)
    (original : Clearance.Pair.Basic.Certificate
      prepared.edge.realPart prepared.edge.imagPart (physicalInterval cell)) :
    Clearance.Pair.Basic.Certificate clearing.edge.realPart clearing.edge.imagPart unitBounds where
  bound := clearing.floorBound ^ 2 * original.bound
  positive := Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct clearing.floorBound_positive 2) original.positive
  lower := by
    intro time inside
    have originalBound := original.lower (sortedReading cell time) (sortedReading_inside cell time inside)
    have scaleBound := Arithmetic.pow_le_pow_direct clearing.floorBound_positive.le
      (clearing.floorBound_lower time inside) 2
    have bound := Arithmetic.mul_le_mul_direct scaleBound originalBound original.positive.le
      (Arithmetic.sq_nonneg_direct _)
    have value := clearing.value 1 time inside
    have real := congrArg Pair.re value
    have imag := congrArg Pair.im value
    change clearing.edge.realPart.eval time = _ at real
    change clearing.edge.imagPart.eval time = _ at imag
    rw [real, imag]
    exact bound.trans_eq (by dsimp only [Pair.scale, Turn.Path.value]; ring1)

/-- Independently scan the retained mapped edge using its actual whole-unit clearance.

The physical clearance is transported through the original map and retained
denominator floor; the comparison constructs its own resolution and traversal.
-/
def SortedClearing.comparison {start stop parameter : Rational} {prepared : Turning.Prepared curve start stop}
    {cell : Oriented prepared.differential source target} (clearing : SortedClearing prepared cell)
    (original : Clearance.Pair.Basic.Certificate
      prepared.edge.realPart prepared.edge.imagPart (physicalInterval cell)) (positive : 0 < parameter) :
    Turn.Path.Winding.Comparison clearing.edge parameter := by
  have proper : clearing.edge.start < clearing.edge.stop := by
    rw [clearing.edge_start, clearing.edge_stop]
    decide
  apply Turn.Path.Winding.Comparison.ofClearance clearing.edge positive proper
  have mapped := clearing.clearance original
  refine ⟨mapped.bound, mapped.positive, ?_⟩
  intro time inside
  apply mapped.lower time
  change clearing.edge.start ≤ time ∧ time ≤ clearing.edge.stop at inside
  rw [clearing.edge_start, clearing.edge_stop] at inside
  exact inside

/-- A cut lift transports back to its original cover along an interval equality. -/
private theorem cutLift_transport {edge : PolynomialEdge} {first second : Rat.Interval.Bounds}
    (same : first = second) (cover : Turn.Path.Cover edge first) (reading : Rational → Rational)
    (lift : Turn.Path.Cover.CutLift (same ▸ cover) reading 0 1) :
    Turn.Path.Cover.CutLift cover reading 0 1 := by
  cases same
  exact lift

/-- The independently retained mapped scan agrees with the original sorted restriction.

The original restriction's own cover supplies its recursively lifted cuts.
Endpoint and monotonicity evidence comes from the original parameterization,
and the retained common denominator gives the actual positive scale.
-/
theorem SortedClearing.readings_eq {start stop parameter : Rational}
    {prepared : Turning.Prepared curve start stop} {cell : Oriented prepared.differential source target}
    (clearing : SortedClearing prepared cell)
    (original : Turn.Path.Winding.Comparison (coverEdge prepared cell) parameter)
    (mapped : Turn.Path.Winding.Comparison clearing.edge parameter) :
    mapped.traversal.crossings = original.traversal.crossings ∧
      clearing.edge.doubledWinding = (coverEdge prepared cell).doubledWinding ∧
      mapped.traversal.turn = original.traversal.turn := by
  have physical := coverComparison_interval prepared cell original
  have unit := clearing.comparison_interval mapped
  let reading := sortedReading cell
  let factor := fun time : Rational => Evaluation.scalarEval time clearing.denominator ^ 2
  have initial : reading mapped.interval.lower = original.interval.lower := by
    rw [unit, physical]
    exact sortedReading_first cell
  have terminal : reading mapped.interval.upper = original.interval.upper := by
    rw [unit, physical]
    exact sortedReading_last cell
  have monotone : ∀ first last, mapped.interval.Contains first → mapped.interval.Contains last →
      first ≤ last → reading first ≤ reading last := by
    intro first last firstInside lastInside ordered
    rw [unit] at firstInside lastInside
    exact sortedReading_monotone cell first last firstInside lastInside ordered
  have positive : ∀ time, mapped.interval.Contains time → 0 < factor time := by
    intro time inside
    rw [unit] at inside
    exact clearing.scale_positive time inside
  have scaled : ∀ time, mapped.interval.Contains time →
      Turn.Path.value clearing.edge parameter time = Pair.scale (factor time)
        (Turn.Path.value (coverEdge prepared cell) parameter (reading time)) := by
    intro time inside
    rw [unit] at inside
    rw [coverEdge_value]
    exact clearing.value parameter time inside
  have cuts : Turn.Path.Cover.CutLift original.traversal.cover reading
      mapped.interval.lower mapped.interval.upper := by
    rw [unit]
    exact cutLift_transport physical original.traversal.cover reading
      (cutLift prepared cell (physical ▸ original.traversal.cover))
  exact ⟨original.crossings_eq_of_reparameterization mapped reading factor initial terminal
      monotone positive scaled cuts,
    original.raw_eq_of_reparameterization mapped reading factor initial terminal monotone positive scaled cuts,
    original.turn_eq_of_reparameterization mapped reading factor initial terminal monotone positive scaled cuts⟩

/-- Reversing both retained scans preserves their signed comparison.

The unit edge is traversed from one to zero using its actual retained scan.
For a backward original cell, `sortedReading_backward` identifies this
traversal with its supplied reversed map at complementary time.
-/
theorem SortedClearing.reversed_readings_eq {start stop parameter : Rational}
    {prepared : Turning.Prepared curve start stop} {cell : Oriented prepared.differential source target}
    (clearing : SortedClearing prepared cell)
    (original : Turn.Path.Winding.Comparison (coverEdge prepared cell) parameter)
    (mapped : Turn.Path.Winding.Comparison clearing.edge parameter) :
    (Winding.Reversal.ofComparison mapped).crossings =
        (Winding.Reversal.ofComparison original).crossings ∧
      clearing.edge.reverse.doubledWinding = (coverEdge prepared cell).reverse.doubledWinding ∧
      (Winding.Reversal.ofComparison mapped).turn =
        (Winding.Reversal.ofComparison original).turn := by
  have same := clearing.readings_eq original mapped
  refine ⟨?_, ?_, ?_⟩
  · rw [Winding.Reversal.ofComparison_crossings, Winding.Reversal.ofComparison_crossings,
      same.1]
  · rw [PolynomialEdge.doubledWinding_reverse, PolynomialEdge.doubledWinding_reverse, same.2.1]
  · rw [Winding.Reversal.ofComparison_turn, Winding.Reversal.ofComparison_turn, same.2.2]

/-- The reversed unit traversal reads the selected original backward map at the actual time.

The original retained reversal relates that selected map to the sorted parent
at complementary time. The cleared polynomial is evaluated at `1 - time`.
-/
theorem SortedClearing.backward_value {start stop : Rational} {prepared : Turning.Prepared curve start stop}
    (parent : Cell prepared.differential target source) (reverse : Reversal parent)
    (clearing : SortedClearing prepared (backward parent reverse)) (parameter time : Rational)
    (inside : unitBounds.Contains time) :
    Turn.Path.value clearing.edge parameter (1 - time) =
      Pair.scale (Evaluation.scalarEval (1 - time) clearing.denominator ^ 2)
        (Turn.Path.value prepared.edge parameter
          ((Reversal.map reverse).eval (Gaussian.Cast.Path.ofCoordinate time)).re) := by
  change (0 : Rational) ≤ time ∧ time ≤ 1 at inside
  have complementInside : unitBounds.Contains (1 - time) := by
    change (0 : Rational) ≤ 1 - time ∧ 1 - time ≤ 1
    exact ⟨Arithmetic.sub_nonneg_direct inside.2,
      (Arithmetic.sub_le_sub_left_direct inside.1 1).trans_eq (by ring1)⟩
  have result := clearing.value parameter (1 - time) complementInside
  rw [sortedReading_backward] at result
  have complement : (1 : Rational) - (1 - time) = time := by ring1
  rw [complement] at result
  exact result

/-- Compare the actual backward occurrence with its retained physical reversal.

The mapped edge is traversed from one to zero. The original reversal keeps
its own forward comparison and all its caches; the complementary map relation
identifies this unit traversal with the selected backward occurrence.
-/
theorem SortedClearing.backward_readings {start stop parameter : Rational}
    {prepared : Turning.Prepared curve start stop} (parent : Cell prepared.differential target source)
    (reverse : Reversal parent) (clearing : SortedClearing prepared (backward parent reverse))
    (original : Winding.Reversal (prepared.edge.restrict source.time target.time) parameter)
    (mapped : Turn.Path.Winding.Comparison clearing.edge parameter) :
    (Winding.Reversal.ofComparison mapped).crossings = original.crossings ∧
      clearing.edge.reverse.doubledWinding = (prepared.edge.restrict source.time target.time).doubledWinding ∧
      (Winding.Reversal.ofComparison mapped).turn = original.turn := by
  have readings := clearing.readings_eq original.original mapped
  refine ⟨?_, ?_, ?_⟩
  · rw [Winding.Reversal.ofComparison_crossings]
    exact congrArg Int.neg readings.1
  · have raw := readings.2.1
    change clearing.edge.doubledWinding = (prepared.edge.restrict source.time target.time).reverse.doubledWinding at raw
    rw [PolynomialEdge.doubledWinding_reverse] at raw
    rw [PolynomialEdge.doubledWinding_reverse, raw, Int.neg_neg]
  · rw [Winding.Reversal.ofComparison_turn]
    exact congrArg Turn.Lifted.inverse readings.2.2

/-- Compare a forward mapped scan with the actual restriction entry of the original whole scan. -/
theorem SortedClearing.forward_restriction_readings {start stop parameter : Rational}
    {prepared : Turning.Prepared curve start stop} (parent : Cell prepared.differential source target)
    (clearing : SortedClearing prepared (forward parent)) (whole : Turn.Path.Winding.Comparison prepared.edge parameter)
    (strict : source.time < target.time) (sourceInside : whole.interval.Contains source.time)
    (targetInside : whole.interval.Contains target.time)
    (mapped : Turn.Path.Winding.Comparison clearing.edge parameter) :
    mapped.traversal.crossings =
        (restrictionEntry prepared whole (forward parent) strict sourceInside targetInside).crossings ∧
      clearing.edge.doubledWinding = (prepared.edge.restrict source.time target.time).doubledWinding ∧
      mapped.traversal.turn =
        (restrictionEntry prepared whole (forward parent) strict sourceInside targetInside).turn := by
  rw [restrictionEntry_forward]
  exact clearing.readings_eq (Turn.Path.Winding.Comparison.ofClearance
    (prepared.edge.restrict source.time target.time) whole.traversal.positive strict
    (whole.retained_clearance.restrict ⟨sourceInside.1, targetInside.2⟩)) mapped

/-- Compare a backward mapped traversal with the original whole scan's actual descending restriction entry. -/
theorem SortedClearing.backward_restriction_readings {start stop parameter : Rational}
    {prepared : Turning.Prepared curve start stop} (parent : Cell prepared.differential target source)
    (reverse : Reversal parent) (clearing : SortedClearing prepared (backward parent reverse))
    (whole : Turn.Path.Winding.Comparison prepared.edge parameter) (strict : target.time < source.time)
    (sourceInside : whole.interval.Contains source.time) (targetInside : whole.interval.Contains target.time)
    (mapped : Turn.Path.Winding.Comparison clearing.edge parameter) :
    (Winding.Reversal.ofComparison mapped).crossings =
        (restrictionEntry prepared whole (backward parent reverse) strict sourceInside targetInside).crossings ∧
      clearing.edge.reverse.doubledWinding = (prepared.edge.restrict source.time target.time).doubledWinding ∧
      (Winding.Reversal.ofComparison mapped).turn =
        (restrictionEntry prepared whole (backward parent reverse) strict sourceInside targetInside).turn := by
  rw [restrictionEntry_backward]
  exact clearing.backward_readings parent reverse (Winding.Reversal.ofClearance
    (prepared.edge.restrict source.time target.time) whole.traversal.positive strict
    (whole.retained_clearance.restrict ⟨targetInside.1, sourceInside.2⟩)) mapped

/-- A stationary original occurrence has zero readings on its actual mapped unit scan.

The unit scan is compared with the retained physical restriction. Its
singleton physical interval makes that original traversal constant; the
mapped edge itself still has its full unit interval and its own scan.
-/
theorem SortedClearing.stationary_readings {start stop parameter : Rational}
    {prepared : Turning.Prepared curve start stop} {cell : Oriented prepared.differential source target}
    (clearing : SortedClearing prepared cell) (same : source.time = target.time)
    (original : Turn.Path.Winding.Comparison (coverEdge prepared cell) parameter)
    (mapped : Turn.Path.Winding.Comparison clearing.edge parameter) :
    mapped.traversal.crossings = 0 ∧ clearing.edge.doubledWinding = 0 ∧
      mapped.traversal.turn = Turn.Lifted.zero mapped.traversal.positive := by
  have interval := coverComparison_interval prepared cell original
  have endpoints : original.interval.lower = original.interval.upper := by
    rw [interval]
    cases cell with
    | inl _ => exact same
    | inr _ => exact same.symm
  have constant : ∀ first last, original.interval.Contains first → original.interval.Contains last →
      Turn.Path.value (coverEdge prepared cell) parameter first =
        Turn.Path.value (coverEdge prepared cell) parameter last := by
    intro first last firstInside lastInside
    have firstEq : first = original.interval.lower :=
      (firstInside.2.trans_eq endpoints.symm).antisymm firstInside.1
    have lastEq : last = original.interval.lower :=
      (lastInside.2.trans_eq endpoints.symm).antisymm lastInside.1
    rw [firstEq, lastEq]
  have crossings := original.traversal.crossings_of_constant constant
  have edgeEndpoints : (coverEdge prepared cell).start = (coverEdge prepared cell).stop :=
    original.start_eq.symm.trans (endpoints.trans original.stop_eq)
  have raw : (coverEdge prepared cell).doubledWinding = 0 := by
    have result := original.raw_eq
    rw [crossings, ← edgeEndpoints] at result
    exact result.trans (by ring1)
  have readings := clearing.readings_eq original mapped
  exact ⟨readings.1.trans crossings, readings.2.1.trans raw,
    readings.2.2.trans (original.traversal.turn_of_constant constant)⟩

/-- A stationary sorted occurrence reads its original common physical endpoint throughout the unit cell. -/
theorem sortedReading_stationary (cell : Oriented differential source target) (same : source.time = target.time)
    (time : Rational) (inside : unitBounds.Contains time) : sortedReading cell time = source.time := by
  cases cell with
  | inl parent =>
    have reading := congrArg Gaussian.Basic.re
      (stationary_map (forward parent) same time inside.1 inside.2)
    exact reading
  | inr reversed =>
    cases reversed with
    | mk parent reverse =>
      have reading := congrArg Gaussian.Basic.re
        (stationary_map (forward parent) same.symm time inside.1 inside.2)
      have sorted := sortedReading_backward_parent parent reverse time inside.1 inside.2
      exact sorted.trans (reading.trans same.symm)

/-- A stationary common-cleared edge reads the original prepared edge at the common endpoint. -/
theorem SortedClearing.stationary_value {start stop : Rational} {prepared : Turning.Prepared curve start stop}
    {cell : Oriented prepared.differential source target} (clearing : SortedClearing prepared cell)
    (same : source.time = target.time) (parameter time : Rational) (inside : unitBounds.Contains time) :
    Turn.Path.value clearing.edge parameter time =
      Pair.scale (Evaluation.scalarEval time clearing.denominator ^ 2)
        (Turn.Path.value prepared.edge parameter source.time) := by
  rw [← sortedReading_stationary cell same time inside]
  exact clearing.value parameter time inside

/-- A comparison over a singleton edge has its actual zero displacement. -/
private theorem comparison_singleton_turn {parameter : Rational}
    {edge : PolynomialEdge} (comparison : Winding.Comparison edge parameter) (same : edge.start = edge.stop) :
    comparison.traversal.turn = Turn.Lifted.zero comparison.traversal.positive := by
  have endpoints : comparison.interval.lower = comparison.interval.upper :=
    comparison.start_eq.trans (same.trans comparison.stop_eq.symm)
  have constant : ∀ first last, comparison.interval.Contains first → comparison.interval.Contains last →
      Turn.Path.value edge parameter first = Turn.Path.value edge parameter last := by
    intro first last firstInside lastInside
    have firstEq : first = comparison.interval.lower :=
      (firstInside.2.trans_eq endpoints.symm).antisymm firstInside.1
    have lastEq : last = comparison.interval.lower :=
      (lastInside.2.trans_eq endpoints.symm).antisymm lastInside.1
    rw [firstEq, lastEq]
  exact comparison.traversal.turn_of_constant constant

/-- A mapped scan agrees with any retained original restriction entry in its chosen orientation.

A backward occurrence reads the reversal of the sorted unit scan. A stationary
occurrence uses the original singleton and retains zero raw index.
-/
theorem SortedClearing.entry_readings {start stop parameter : Rational}
    {prepared : Turning.Prepared curve start stop} {cell : Oriented prepared.differential source target}
    (clearing : SortedClearing prepared cell) (whole : Winding.Comparison prepared.edge parameter)
    (strict : source.time ≠ target.time → Strict cell)
    (sourceInside : whole.interval.Contains source.time)
    (original : Winding.Comparison (coverEdge prepared cell) parameter)
    (mapped : Winding.Comparison clearing.edge parameter)
    (entry : Turn.Path.Branch.Mixed.Entry (prepared.edge.restrict source.time target.time) parameter) :
    (if cell.isBackward then (Winding.Reversal.ofComparison mapped).crossings else mapped.traversal.crossings) =
        entry.crossings ∧
      (if cell.isBackward then clearing.edge.reverse.doubledWinding else clearing.edge.doubledWinding) =
        (prepared.edge.restrict source.time target.time).doubledWinding ∧
      (if cell.isBackward then (Winding.Reversal.ofComparison mapped).turn else mapped.traversal.turn) =
        entry.turn := by
  by_cases same : source.time = target.time
  · have readings := clearing.stationary_readings same original mapped
    have raw : (prepared.edge.restrict source.time target.time).doubledWinding = 0 := by
      rw [← same]
      exact Winding.Stationary.raw whole.traversal.positive whole whole.retained_clearance source.time sourceInside
    have entryCrossings : entry.crossings = 0 := by
      cases entry with
      | forward comparison =>
          have interval : comparison.interval.lower = comparison.interval.upper :=
            comparison.start_eq.trans (same.trans comparison.stop_eq.symm)
          have constant : ∀ first last, comparison.interval.Contains first → comparison.interval.Contains last →
              Turn.Path.value (prepared.edge.restrict source.time target.time) parameter first =
                Turn.Path.value (prepared.edge.restrict source.time target.time) parameter last := by
            intro first last firstInside lastInside
            have firstEq : first = comparison.interval.lower :=
              (firstInside.2.trans_eq interval.symm).antisymm firstInside.1
            have lastEq : last = comparison.interval.lower :=
              (lastInside.2.trans_eq interval.symm).antisymm lastInside.1
            rw [firstEq, lastEq]
          exact comparison.traversal.crossings_of_constant constant
      | descending reversal =>
          have interval : reversal.original.interval.lower = reversal.original.interval.upper :=
            reversal.original.start_eq.trans (same.symm.trans reversal.original.stop_eq.symm)
          have constant : ∀ first last, reversal.original.interval.Contains first →
              reversal.original.interval.Contains last →
              Turn.Path.value (prepared.edge.restrict source.time target.time).reverse parameter first =
                Turn.Path.value (prepared.edge.restrict source.time target.time).reverse parameter last := by
            intro first last firstInside lastInside
            have firstEq : first = reversal.original.interval.lower :=
              (firstInside.2.trans_eq interval.symm).antisymm firstInside.1
            have lastEq : last = reversal.original.interval.lower :=
              (lastInside.2.trans_eq interval.symm).antisymm lastInside.1
            rw [firstEq, lastEq]
          change -reversal.original.traversal.crossings = 0
          rw [reversal.original.traversal.crossings_of_constant constant]
          rfl
    have entryTurn : entry.turn = Turn.Lifted.zero whole.traversal.positive := by
      cases entry with
      | forward comparison => exact comparison_singleton_turn comparison same
      | descending reversal =>
          change reversal.original.traversal.turn.inverse = _
          rw [comparison_singleton_turn reversal.original same.symm, Turn.Lifted.inverse_zero]
    cases cell with
    | inl parent =>
        exact ⟨readings.1.trans entryCrossings.symm, readings.2.1.trans raw.symm,
          readings.2.2.trans entryTurn.symm⟩
    | inr reversed =>
        refine ⟨?_, ?_, ?_⟩
        · rw [Winding.Reversal.ofComparison_crossings, readings.1, entryCrossings]
          rfl
        · rw [PolynomialEdge.doubledWinding_reverse, readings.2.1, raw]
          rfl
        · change (Winding.Reversal.ofComparison mapped).turn = entry.turn
          rw [Winding.Reversal.ofComparison_turn, readings.2.2, Turn.Lifted.inverse_zero, entryTurn]
  · cases cell with
    | inl parent =>
        cases entry with
        | forward comparison =>
            have readings := clearing.readings_eq original mapped
            exact ⟨readings.1.trans (original.crossings_eq comparison), readings.2.1,
              readings.2.2.trans (original.turn_eq comparison)⟩
        | descending reversal =>
            have order : target.time ≤ source.time := by
              exact reversal.original.start_eq.symm.le.trans
                (reversal.original.interval.valid.trans reversal.original.stop_eq.le)
            exact False.elim ((not_lt_of_ge order) (strict same))
    | inr reversed =>
        cases entry with
        | forward comparison =>
            have order : source.time ≤ target.time := by
              exact comparison.start_eq.symm.le.trans (comparison.interval.valid.trans comparison.stop_eq.le)
            exact False.elim ((not_lt_of_ge order) (strict same))
        | descending reversal =>
            exact clearing.backward_readings reversed.1 reversed.2 reversal mapped

end Oriented

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Cell

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Word.Oriented

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn.Path

variable {curve : RationalCurve} {source : BranchAt curve} {targets : List (BranchAt curve)}
variable {start stop parameter : Rational} {prepared : Turning.Prepared curve start stop}
variable {whole : Winding.Comparison prepared.edge parameter}
variable {word : Oriented prepared.differential source targets}
variable {strict : ∀ index, (word.sourceIndex index).time ≠ (word.targetIndex index).time →
  Cell.Oriented.Strict (word.step index)}
variable {sourceInside : ∀ index, whole.interval.Contains (word.sourceIndex index).time}
variable {targetInside : ∀ index, whole.interval.Contains (word.targetIndex index).time}

/-- Restrict the bank's retained whole clearance to the physical interval of an original occurrence. -/
def RestrictionBank.physicalClearance (bank : RestrictionBank prepared whole word strict sourceInside targetInside)
    (index : Fin targets.length) : Clearance.Pair.Basic.Certificate
      prepared.edge.realPart prepared.edge.imagPart (Cell.Oriented.physicalInterval (word.step index)) := by
  cases h : word.step index with
  | inl cell => exact bank.clearance.val.restrict ⟨(sourceInside index).1, (targetInside index).2⟩
  | inr reversed => exact bank.clearance.val.restrict ⟨(targetInside index).1, (sourceInside index).2⟩

/-- Prepare the sorted mapped edge of the original indexed word occurrence. -/
def RestrictionBank.sortedClearing (_bank : RestrictionBank prepared whole word strict sourceInside targetInside)
    (index : Fin targets.length) : Cell.Oriented.SortedClearing prepared (word.step index) :=
  Cell.Oriented.SortedClearing.prepare prepared (word.step index)

/-- Independently scan the actual mapped occurrence using the bank's retained physical clearance. -/
def RestrictionBank.mappedComparison (bank : RestrictionBank prepared whole word strict sourceInside targetInside)
    (index : Fin targets.length) : Winding.Comparison (bank.sortedClearing index).edge parameter :=
  (bank.sortedClearing index).comparison (bank.physicalClearance index) whole.traversal.positive

/-- Scan the sorted physical restriction using the same retained whole clearance.

A singleton adopts the whole comparison's original sample. Moving occurrences
use their actual strict orientation and the bank's restricted clearance.
-/
def RestrictionBank.originalComparisonWithClearance
    (bank : RestrictionBank prepared whole word strict sourceInside targetInside) (index : Fin targets.length)
    (physical : Clearance.Pair.Basic.Certificate prepared.edge.realPart prepared.edge.imagPart
      (Cell.Oriented.physicalInterval (word.step index))) :
    Winding.Comparison (Cell.Oriented.coverEdge prepared (word.step index)) parameter := by
  by_cases same : (word.sourceIndex index).time = (word.targetIndex index).time
  · cases h : word.step index with
    | inl cell =>
        have edgeEq : Cell.Oriented.coverEdge prepared (.inl cell) =
            prepared.edge.restrict (word.sourceIndex index).time (word.sourceIndex index).time := by
          change prepared.edge.restrict _ _ = _
          rw [same]
        exact edgeEq.symm ▸ Winding.Stationary.comparison whole.traversal.positive whole
          bank.clearance.val (word.sourceIndex index).time (sourceInside index)
    | inr reversed =>
        have edgeEq : Cell.Oriented.coverEdge prepared (.inr reversed) =
            prepared.edge.restrict (word.sourceIndex index).time (word.sourceIndex index).time := by
          change (prepared.edge.restrict _ _).reverse = _
          rw [same]
          cases prepared.edge
          rfl
        exact edgeEq.symm ▸ Winding.Stationary.comparison whole.traversal.positive whole
          bank.clearance.val (word.sourceIndex index).time (sourceInside index)
  · have ordered := strict index same
    cases h : word.step index with
    | inl cell =>
        rw [h] at ordered
        change (word.sourceIndex index).time < (word.targetIndex index).time at ordered
        change Winding.Comparison (prepared.edge.restrict (word.sourceIndex index).time
          (word.targetIndex index).time) parameter
        apply Winding.Comparison.ofClearance _ whole.traversal.positive ordered
        rw [h] at physical
        exact physical
    | inr reversed =>
        rw [h] at ordered
        change (word.targetIndex index).time < (word.sourceIndex index).time at ordered
        change Winding.Comparison (prepared.edge.restrict (word.targetIndex index).time
          (word.sourceIndex index).time) parameter
        apply Winding.Comparison.ofClearance _ whole.traversal.positive ordered
        rw [h] at physical
        exact physical

/-- Construct the original sorted comparison from the bank's restricted physical clearance. -/
def RestrictionBank.originalComparison (bank : RestrictionBank prepared whole word strict sourceInside targetInside)
    (index : Fin targets.length) : Winding.Comparison (Cell.Oriented.coverEdge prepared (word.step index)) parameter :=
  bank.originalComparisonWithClearance index (bank.physicalClearance index)

/-- The indexed mapped and physical comparisons have identical sorted readings. -/
theorem RestrictionBank.sorted_readings
    (bank : RestrictionBank prepared whole word strict sourceInside targetInside) (index : Fin targets.length) :
    (bank.mappedComparison index).traversal.crossings = (bank.originalComparison index).traversal.crossings ∧
      (bank.sortedClearing index).edge.doubledWinding =
        (Cell.Oriented.coverEdge prepared (word.step index)).doubledWinding ∧
      (bank.mappedComparison index).traversal.turn = (bank.originalComparison index).traversal.turn :=
  (bank.sortedClearing index).readings_eq (bank.originalComparison index) (bank.mappedComparison index)

/-- Read the mapped traversal's signed crossings in the original occurrence orientation. -/
def RestrictionBank.mappedCrossings
    (bank : RestrictionBank prepared whole word strict sourceInside targetInside) (index : Fin targets.length) : Int :=
  if (word.step index).isBackward then (Winding.Reversal.ofComparison (bank.mappedComparison index)).crossings
  else (bank.mappedComparison index).traversal.crossings

/-- Read the actual mapped Cauchy index with the original occurrence orientation. -/
def RestrictionBank.mappedRaw
    (bank : RestrictionBank prepared whole word strict sourceInside targetInside) (index : Fin targets.length) : Int :=
  if (word.step index).isBackward then (bank.sortedClearing index).edge.reverse.doubledWinding
  else (bank.sortedClearing index).edge.doubledWinding

/-- Read the mapped traversal's signed turn in the original occurrence orientation. -/
def RestrictionBank.mappedTurn
    (bank : RestrictionBank prepared whole word strict sourceInside targetInside) (index : Fin targets.length) :
    Turn.Lifted parameter :=
  if (word.step index).isBackward then (Winding.Reversal.ofComparison (bank.mappedComparison index)).turn
  else (bank.mappedComparison index).traversal.turn

/-- The signed mapped scan agrees with this occurrence's retained original bank entry.

The raw winding remains the actual signed Cauchy index of the corresponding
original restriction, with no uncorrected whole-word sum asserted.
-/
theorem RestrictionBank.mapped_readings
    (bank : RestrictionBank prepared whole word strict sourceInside targetInside) (index : Fin targets.length) :
    bank.mappedCrossings index = (bank.entries.get index).crossings ∧
      bank.mappedRaw index =
        (prepared.edge.restrict (word.restrictionInterval index).start
          (word.restrictionInterval index).finish).doubledWinding ∧
      bank.mappedTurn index = (bank.entries.get index).turn := by
  exact (bank.sortedClearing index).entry_readings whole (strict index) (sourceInside index)
    (bank.originalComparison index) (bank.mappedComparison index) (bank.entries.get index)

set_option genInjectivity false in
/-- One original occurrence with its cached clearance, sorted scans and original bank entry.

The index and bank identify the original word and its whole clearance. The
stored values are the actual constructions over that occurrence, not a new word.
-/
structure RestrictionBank.MappedOccurrence
    (bank : RestrictionBank prepared whole word strict sourceInside targetInside) (index : Fin targets.length) where
  /-- The physical restriction of the bank's original whole clearance. -/
  clearance : {value : Clearance.Pair.Basic.Certificate prepared.edge.realPart prepared.edge.imagPart
    (Cell.Oriented.physicalInterval (word.step index)) // value = bank.physicalClearance index}
  /-- The original occurrence's retained common-cleared mapped edge. -/
  clearing : {value : Cell.Oriented.SortedClearing prepared (word.step index) // value = bank.sortedClearing index}
  /-- The original sorted physical comparison, including its singleton sample. -/
  original : {value : Winding.Comparison (Cell.Oriented.coverEdge prepared (word.step index)) parameter //
    value = bank.originalComparison index}
  /-- The separately computed comparison of the retained mapped edge. -/
  mapped : Winding.Comparison clearing.val.edge parameter
  /-- The mapped scan uses the same stored clearance and clearing. -/
  mapped_original : mapped = clearing.val.comparison clearance.val whole.traversal.positive
  /-- The exact pre-existing restriction entry at this index. -/
  entry : {value : Turn.Path.Branch.Mixed.Entry
    (prepared.edge.restrict (word.restrictionInterval index).start (word.restrictionInterval index).finish) parameter //
    value = bank.entries.get index}

constructive_injectivity RestrictionBank.MappedOccurrence

/-- Materialize one indexed occurrence once, retaining all scans and the original bank entry. -/
def RestrictionBank.mappedOccurrence
    (bank : RestrictionBank prepared whole word strict sourceInside targetInside) (index : Fin targets.length) :
    bank.MappedOccurrence index :=
  let clearance := bank.physicalClearance index
  let clearing := bank.sortedClearing index
  ⟨⟨clearance, rfl⟩, ⟨clearing, rfl⟩, ⟨bank.originalComparisonWithClearance index clearance, rfl⟩,
    clearing.comparison clearance whole.traversal.positive, rfl, ⟨bank.entries.get index, rfl⟩⟩

/-- The saved scan and saved original entry agree in the actual signed occurrence orientation. -/
theorem RestrictionBank.MappedOccurrence.readings
    {bank : RestrictionBank prepared whole word strict sourceInside targetInside} {index : Fin targets.length}
    (occurrence : bank.MappedOccurrence index) :
    (if (word.step index).isBackward then (Winding.Reversal.ofComparison occurrence.mapped).crossings
      else occurrence.mapped.traversal.crossings) = occurrence.entry.val.crossings ∧
    (if (word.step index).isBackward then occurrence.clearing.val.edge.reverse.doubledWinding
      else occurrence.clearing.val.edge.doubledWinding) =
        (prepared.edge.restrict (word.restrictionInterval index).start
          (word.restrictionInterval index).finish).doubledWinding ∧
    (if (word.step index).isBackward then (Winding.Reversal.ofComparison occurrence.mapped).turn
      else occurrence.mapped.traversal.turn) = occurrence.entry.val.turn :=
  occurrence.clearing.val.entry_readings whole (strict index) (sourceInside index)
    occurrence.original.val occurrence.mapped occurrence.entry.val

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Word.Oriented

end
