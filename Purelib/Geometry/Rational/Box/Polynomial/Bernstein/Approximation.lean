module

public import Purelib.Geometry.Rational.Box.Polynomial.Bernstein.SourceBounds
public import Purelib.Approximation.Rational.Bernstein.Weights
public import Purelib.Polynomial.Ascending.Rational.Bernstein.Basis
public import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Data.Vector.Basic
import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Approximation.Rational.Bernstein.TensorBound
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Sampled tensor Bernstein polynomials on rational boxes

The sample table is evaluated on the original box grid. The sparse polynomial
consumes that table, including its signed values, rather than the polynomial
used to establish the source's oscillation modulus.
-/

public section

namespace Purelib.Geometry.Rational.Box.Bernstein

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Box.PolynomialBoundary
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Approximation.Rational
open Purelib.Approximation.Rational.Bernstein
open Purelib.Polynomial.Ascending.Rational.Bernstein
open Purelib.Algebra.FiniteSum
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

/-- The original box point indexed by two bounded unit-grid nodes. -/
@[expose] def gridPoint (box : Box) (degree : Nat) (x y : Fin (degree + 1)) : Canonical :=
  ⟨box.xLower + (box.xUpper - box.xLower) * Grid.Unit.node degree x,
    box.yLower + (box.yUpper - box.yLower) * Grid.Unit.node degree y⟩

/-- An affine image of a unit parameter remains between its original ordered endpoints. -/
private theorem coordinate_inside (lower upper t : Rational) (ordered : lower ≤ upper)
    (unit : 0 ≤ t ∧ t ≤ 1) :
    lower ≤ lower + (upper - lower) * t ∧ lower + (upper - lower) * t ≤ upper := by
  have width := Arithmetic.sub_nonneg_direct ordered
  have first := Arithmetic.mul_nonneg_direct width unit.1
  have last := Arithmetic.mul_le_mul_of_nonneg_left_direct unit.2 width
  constructor
  · calc
      lower = lower + 0 := by ring1
      _ ≤ lower + (upper - lower) * t :=
        Arithmetic.add_le_add_direct le_rfl first
  · calc
      lower + (upper - lower) * t ≤ lower + (upper - lower) * 1 :=
        Arithmetic.add_le_add_direct le_rfl last
      _ = upper := by ring1

/-- Every node of a positive tensor grid belongs to the same original closed box. -/
theorem gridPoint_inside (box : Box) (degree : Nat) (positive : 0 < degree)
    (x y : Fin (degree + 1)) : box.Contains (gridPoint box degree x y) := by
  have horizontal := coordinate_inside box.xLower box.xUpper (Grid.Unit.node degree x)
    box.x_valid (Grid.Unit.node_bounds positive x)
  have vertical := coordinate_inside box.yLower box.yUpper (Grid.Unit.node degree y)
    box.y_valid (Grid.Unit.node_bounds positive y)
  exact ⟨horizontal.1, horizontal.2, vertical.1, vertical.2⟩

/-- Evaluate the supplied source at every original grid point and retain the ordered table. -/
@[expose] def samples (box : Box) (source : Canonical → Rational) (degree : Nat) :
    Data.Vector (Data.Vector Rational (degree + 1)) (degree + 1) :=
  vectorOfFn fun x => vectorOfFn fun y => source (gridPoint box degree x y)

/-- A table entry is the fresh source evaluation at its original grid point. -/
theorem samples_apply (box : Box) (source : Canonical → Rational) (degree : Nat)
    (x y : Fin (degree + 1)) :
    samples box source degree x y = source (gridPoint box degree x y) := by
  rewrite [samples, vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- The normalized reading is zero when the original interval has zero width. -/
theorem normalized_zero (lower value : Rational) :
    (value - lower) * (lower - lower)⁻¹ = 0 := by
  have width : lower - lower = 0 := by ring1
  rewrite [width, Data.Rat.Fraction.Field.inv_zero, Data.Rat.Fraction.Field.mul_zero_direct]
  rfl

/-- An original interval point has a normalized reading in the closed unit interval.

The equal-endpoint case uses the zero reciprocal directly; no positive width
or external denominator bound is required. -/
theorem normalized_bounds (lower upper value : Rational) (ordered : lower ≤ upper)
    (inside : lower ≤ value ∧ value ≤ upper) :
    0 ≤ (value - lower) * (upper - lower)⁻¹ ∧
      (value - lower) * (upper - lower)⁻¹ ≤ 1 := by
  by_cases equal : lower = upper
  · subst upper
    rewrite [normalized_zero]
    exact ⟨le_rfl, by decide⟩
  · have strict := lt_of_le_of_ne ordered equal
    have bounds := Data.Rat.Fraction.Order.Field.fraction_inside strict inside
    rewrite [Data.Rat.Fraction.Field.div_eq_mul_inv_direct] at bounds
    exact bounds

/-- The normalized reading reconstructs the same point even on a zero-width interval. -/
theorem normalized_reconstruct (lower upper value : Rational) (ordered : lower ≤ upper)
    (inside : lower ≤ value ∧ value ≤ upper) :
    lower + (upper - lower) * ((value - lower) * (upper - lower)⁻¹) = value := by
  by_cases equal : lower = upper
  · subst upper
    have valueEq : value = lower := le_antisymm inside.2 inside.1
    rewrite [normalized_zero]
    calc
      lower + (lower - lower) * 0 = lower := by ring1
      _ = value := valueEq.symm
  · have positive := Arithmetic.sub_pos_direct (lt_of_le_of_ne ordered equal)
    have cancel := Data.Rat.Fraction.Field.mul_inv_cancel (upper - lower) positive.ne'
    calc
      lower + (upper - lower) * ((value - lower) * (upper - lower)⁻¹) =
          (value - lower) * ((upper - lower) * (upper - lower)⁻¹) + lower := by ring1
      _ = value := by rewrite [cancel]; ring1

/-- Original-grid displacement factors through the same normalized point reading. -/
theorem normalized_grid_difference (lower upper value t : Rational) (ordered : lower ≤ upper)
    (inside : lower ≤ value ∧ value ≤ upper) :
    (lower + (upper - lower) * t - value) ^ 2 =
      (upper - lower) ^ 2 * (t - (value - lower) * (upper - lower)⁻¹) ^ 2 := by
  have reconstruct := normalized_reconstruct lower upper value ordered inside
  calc
    (lower + (upper - lower) * t - value) ^ 2 =
        (lower + (upper - lower) * t -
          (lower + (upper - lower) * ((value - lower) * (upper - lower)⁻¹))) ^ 2 :=
        congrArg (fun q : Rational => (lower + (upper - lower) * t - q) ^ 2) reconstruct.symm
    _ = _ := by ring1

/-- The weighted original-coordinate second moment is bounded by width squared over degree.

The same original grid nodes and normalized point reading appear in the
variance. The identity and bound remain valid when the width is zero. -/
theorem coordinate_variance (lower upper value : Rational) (ordered : lower ≤ upper)
    (inside : lower ≤ value ∧ value ≤ upper) (degree : Nat) (positive : 0 < degree) :
    Fin.sumFin (fun index : Fin (degree + 1) =>
      Basis.weight degree ((value - lower) * (upper - lower)⁻¹) index *
        (lower + (upper - lower) * Grid.Unit.node degree index - value) ^ 2) ≤
      (upper - lower) ^ 2 * (1 / degree) := by
  let t := (value - lower) * (upper - lower)⁻¹
  have unit : 0 ≤ t ∧ t ≤ 1 := normalized_bounds lower upper value ordered inside
  have scalar (index : Fin (degree + 1)) :
      Basis.weight degree t index *
        (lower + (upper - lower) * Grid.Unit.node degree index - value) ^ 2 =
      (upper - lower) ^ 2 * (Basis.weight degree t index *
        (Grid.Unit.node degree index - t) * (Grid.Unit.node degree index - t)) := by
    rewrite [normalized_grid_difference lower upper value (Grid.Unit.node degree index) ordered inside]
    ring1
  calc
    _ = (upper - lower) ^ 2 * Fin.sumFin (fun index : Fin (degree + 1) =>
        Basis.weight degree t index *
          (Grid.Unit.node degree index - t) * (Grid.Unit.node degree index - t)) := by
      rewrite [Fin.sumFin_congr scalar, Fin.sumFin_mul_left]
      rfl
    _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Weights.variance_le degree positive t unit)
      (Arithmetic.sq_nonneg_direct _)

/-- Sum of the squared original box widths used to pay both coordinate variances. -/
@[expose] def widthSquares (box : Box) : Rational :=
  (box.xUpper - box.xLower) ^ 2 + (box.yUpper - box.yLower) ^ 2

/-- The sum of the two original squared widths is nonnegative, including degenerate boxes. -/
theorem widthSquares_nonnegative (box : Box) : 0 ≤ widthSquares box := by
  calc
    (0 : Rational) = 0 + 0 := by ring1
    _ ≤ _ := Arithmetic.add_le_add_direct
      (Arithmetic.sq_nonneg_direct _)
      (Arithmetic.sq_nonneg_direct _)

/-- Select a finite degree paying a two-coordinate variance tail.

The nested allowances retain the actual source magnitude, oscillation
threshold and both original box widths. Adding one in each allowance
also covers vanishing magnitude or width without division by zero. -/
@[expose] def tailDegree (box : Box) (magnitude threshold budget : Rational) : Nat :=
  Weights.degree (Budget.Weighted.allowance
    (Budget.Weighted.allowance budget (4 * magnitude / threshold)) (widthSquares box))

/-- The selected degree is positive even for a degenerate box. -/
theorem tailDegree_positive (box : Box) (magnitude threshold budget : Rational) :
    0 < tailDegree box magnitude threshold budget :=
  Weights.degree_positive _

/-- The explicit finite degree pays the original two-width variance tail. -/
theorem tailDegree_payment (box : Box) (magnitude threshold budget : Rational)
    (magnitudeNonnegative : 0 ≤ magnitude) (thresholdPositive : 0 < threshold)
    (budgetPositive : 0 < budget) :
    (4 * magnitude / threshold) *
      (widthSquares box * (1 / (tailDegree box magnitude threshold budget : Rational))) ≤ budget := by
  let factor := 4 * magnitude / threshold
  let width := widthSquares box
  let inner := Budget.Weighted.allowance budget factor
  let tolerance := Budget.Weighted.allowance inner width
  have factorNonnegative : 0 ≤ factor := Data.Rat.Fraction.Order.Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide) magnitudeNonnegative) thresholdPositive.le
  have widthNonnegative : 0 ≤ width := widthSquares_nonnegative box
  have innerPositive : 0 < inner := Budget.Weighted.allowance_positive budgetPositive factorNonnegative
  have tolerancePositive : 0 < tolerance := Budget.Weighted.allowance_positive innerPositive widthNonnegative
  have reciprocal := Weights.reciprocal_degree_le tolerance tolerancePositive
  have widthPaid := Budget.Weighted.mul_allowance_le innerPositive.le widthNonnegative
  have factorPaid := Budget.Weighted.mul_allowance_le budgetPositive.le factorNonnegative
  calc
    _ ≤ factor * (width * tolerance) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct reciprocal widthNonnegative)
        factorNonnegative
    _ ≤ factor * inner :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct widthPaid factorNonnegative
    _ ≤ budget := factorPaid

/-- Half the positive unit-scale quarter-radius at an original finite stage. -/
@[expose] def stageBudget (depth : Nat) : Rational := quarterRadius 1 depth / 2

/-- Each original finite stage has a strictly positive squared-error budget. -/
theorem stageBudget_positive (depth : Nat) : 0 < stageBudget depth :=
  Data.Rat.Fraction.Order.Field.div_pos_direct
    (quarterRadius_pos (by decide : (0 : Rational) < 1) depth) (by decide)

/-- Select the stage degree from the original source magnitude and its finite oscillation modulus. -/
@[expose] def stageDegree (box : Box) (horizontal vertical : Nat → Sparse Rational 2)
    (scale : Rational) (depth : Nat) : Nat :=
  tailDegree box (Family.Integrates.sourceMagnitude box horizontal vertical scale)
    (Family.Integrates.sourceTolerance box horizontal vertical scale (stageBudget depth))
    (stageBudget depth)

/-- The original stage's selected tensor degree is positive. -/
theorem stageDegree_positive (box : Box) (horizontal vertical : Nat → Sparse Rational 2)
    (scale : Rational) (depth : Nat) : 0 < stageDegree box horizontal vertical scale depth :=
  tailDegree_positive _ _ _ _

/-- The selected stage degree pays the variance tail using the original source certificate. -/
theorem stageDegree_payment {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
    {family : PolynomialBoundary.Family (box := box) horizontal vertical}
    {source : Canonical → Rational} {scale : Rational} {program : CachedProgram}
    (integrates : Family.Integrates family source scale program) (depth : Nat) :
    (4 * Family.Integrates.sourceMagnitude box horizontal vertical scale /
      Family.Integrates.sourceTolerance box horizontal vertical scale (stageBudget depth)) *
      (widthSquares box * (1 / (stageDegree box horizontal vertical scale depth : Rational))) ≤
        stageBudget depth := by
  let corner : Canonical := ⟨box.xLower, box.yLower⟩
  have inside : box.Contains corner := ⟨le_rfl, box.x_valid, le_rfl, box.y_valid⟩
  have magnitudeNonnegative :
      0 ≤ Family.Integrates.sourceMagnitude box horizontal vertical scale :=
    (Arithmetic.sq_nonneg_direct (source corner)).trans
      (integrates.source_sq_le corner inside)
  have tolerancePositive := integrates.sourceTolerance_pos (stageBudget depth) (stageBudget_positive depth)
  exact tailDegree_payment box _ _ _ magnitudeNonnegative tolerancePositive (stageBudget_positive depth)

/-- Sparse normalized coordinate, using zero when the corresponding width vanishes. -/
@[expose] def parameter (lower upper : Rational) (index : Fin 2) : Sparse Rational 2 :=
  Sparse.mul (Sparse.sub (Sparse.atom index) (Sparse.constant lower))
    (Sparse.constant ((upper - lower)⁻¹))

/-- The sparse Bernstein basis polynomial at an original bounded index. -/
@[expose] def basis (parameter : Sparse Rational 2) (degree : Nat)
    (index : Fin (degree + 1)) : Sparse Rational 2 :=
  Sparse.mul (Sparse.mul (Sparse.pow parameter index.val)
    (Sparse.pow (Sparse.sub (Sparse.constant 1) parameter) (degree - index.val)))
      (Sparse.constant (degree.choose index.val : Rational))

/-- Add a finite indexed family of sparse polynomials in its original order. -/
@[expose] def sum : {count : Nat} → (Fin count → Sparse Rational 2) → Sparse Rational 2
  | 0, _ => Sparse.zero
  | _ + 1, values => Sparse.add (values 0) (sum fun index => values index.succ)

/-- Evaluation of the finite sparse sum is the corresponding rational finite sum. -/
theorem sum_eval {count : Nat} (values : Fin count → Sparse Rational 2)
    (environment : Fin 2 → Rational) :
    (sum values).eval environment =
      Fin.sumFin (fun index => (values index).eval environment) := by
  induction count with
  | zero => rfl
  | succ count previous =>
      rewrite [sum, Sparse.eval_add, Fin.sumFin_succ, previous]
      rfl

/-- The sparse basis reads the exact original scalar Bernstein weight. -/
theorem basis_eval (input : Sparse Rational 2) (degree : Nat) (index : Fin (degree + 1))
    (environment : Fin 2 → Rational) :
    (basis input degree index).eval environment =
      Polynomial.Ascending.Rational.Bernstein.Basis.weight degree (input.eval environment) index := by
  rewrite [basis, Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_pow, Sparse.eval_pow,
    Sparse.eval_sub, Sparse.eval_constant, Sparse.eval_constant]
  rfl

/-- Construct the tensor polynomial from the retained table of fresh source values.

The same table is used as the coefficient input to both nested finite sums.
The reciprocal convention makes each zero-width parameter identically zero.
-/
@[expose] def polynomial (box : Box) (degree : Nat)
    (table : Data.Vector (Data.Vector Rational (degree + 1)) (degree + 1)) : Sparse Rational 2 :=
  let xParameter := parameter box.xLower box.xUpper 0
  let yParameter := parameter box.yLower box.yUpper 1
  sum fun x => sum fun y =>
    Sparse.mul (Sparse.constant (table x y))
      (Sparse.mul (basis xParameter degree x) (basis yParameter degree y))

/-- Sparse normalized-coordinate evaluation uses the original endpoints and coordinate. -/
theorem parameter_eval (lower upper : Rational) (index : Fin 2)
    (environment : Fin 2 → Rational) :
    (parameter lower upper index).eval environment =
      (environment index - lower) * (upper - lower)⁻¹ := by
  rewrite [parameter, Sparse.eval_mul, Sparse.eval_sub, Sparse.eval_atom,
    Sparse.eval_constant, Sparse.eval_constant]
  rfl

/-- The tensor polynomial reads the ordered weighted sum of its retained sample table. -/
theorem polynomial_eval (box : Box) (degree : Nat)
    (table : Data.Vector (Data.Vector Rational (degree + 1)) (degree + 1))
    (environment : Fin 2 → Rational) :
    (polynomial box degree table).eval environment =
      Fin.sumFin (fun x =>
        Fin.sumFin (fun y =>
          table x y *
            (Polynomial.Ascending.Rational.Bernstein.Basis.weight degree
              ((environment 0 - box.xLower) * (box.xUpper - box.xLower)⁻¹) x *
             Polynomial.Ascending.Rational.Bernstein.Basis.weight degree
              ((environment 1 - box.yLower) * (box.yUpper - box.yLower)⁻¹) y))) := by
  rewrite [polynomial, sum_eval]
  apply Fin.sumFin_congr
  intro x
  rewrite [sum_eval]
  apply Fin.sumFin_congr
  intro y
  rewrite [Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_mul, basis_eval, basis_eval,
    parameter_eval, parameter_eval]
  rfl

/-- Construct a tensor polynomial using a single retained original-grid sample table. -/
@[expose] def sampledPolynomial (box : Box) (source : Canonical → Rational) (degree : Nat) :
    Sparse Rational 2 := polynomial box degree (samples box source degree)

/-- Evaluation of the sampled polynomial uses the supplied source at each original grid point. -/
theorem sampledPolynomial_eval (box : Box) (source : Canonical → Rational) (degree : Nat)
    (environment : Fin 2 → Rational) :
    (sampledPolynomial box source degree).eval environment =
      Fin.sumFin (fun x => Fin.sumFin (fun y =>
        source (gridPoint box degree x y) *
          (Polynomial.Ascending.Rational.Bernstein.Basis.weight degree
            ((environment 0 - box.xLower) * (box.xUpper - box.xLower)⁻¹) x *
           Polynomial.Ascending.Rational.Bernstein.Basis.weight degree
            ((environment 1 - box.yLower) * (box.yUpper - box.yLower)⁻¹) y))) := by
  rewrite [sampledPolynomial, polynomial_eval]
  apply Fin.sumFin_congr
  intro x
  apply Fin.sumFin_congr
  intro y
  rewrite [samples_apply]
  rfl

/-- Retain a stage's fresh sample table together with the polynomial built from that same table.

The source is evaluated at the stage-selected original grid, and the
cached table is passed directly to the sparse polynomial constructor. -/
@[expose] def stageData (box : Box) (horizontal vertical : Nat → Sparse Rational 2)
    (scale : Rational) (source : Canonical → Rational) (depth : Nat) :
    Data.Vector (Data.Vector Rational (stageDegree box horizontal vertical scale depth + 1))
      (stageDegree box horizontal vertical scale depth + 1) × Sparse Rational 2 :=
  let degree := stageDegree box horizontal vertical scale depth
  let table := samples box source degree
  (table, polynomial box degree table)

/-- A retained stage table reads the supplied source at its same original grid indices. -/
theorem stageData_sample (box : Box) (horizontal vertical : Nat → Sparse Rational 2)
    (scale : Rational) (source : Canonical → Rational) (depth : Nat)
    (x y : Fin (stageDegree box horizontal vertical scale depth + 1)) :
    (stageData box horizontal vertical scale source depth).1 x y =
      source (gridPoint box (stageDegree box horizontal vertical scale depth) x y) :=
  samples_apply box source _ x y

/-- The retained stage polynomial consumes the exact table retained by that same stage. -/
theorem stageData_polynomial (box : Box) (horizontal vertical : Nat → Sparse Rational 2)
    (scale : Rational) (source : Canonical → Rational) (depth : Nat) :
    (stageData box horizontal vertical scale source depth).2 =
      polynomial box (stageDegree box horizontal vertical scale depth)
        (stageData box horizontal vertical scale source depth).1 := (rfl)

/-- Close original grid points satisfy the source's selected stage oscillation budget.

The movement premises refer to the physical box coordinates, and the
source is evaluated at the same original grid point retained by the stage. -/
theorem stage_near_grid {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
    {family : PolynomialBoundary.Family (box := box) horizontal vertical}
    {source : Canonical → Rational} {scale : Rational} {program : CachedProgram}
    (integrates : Family.Integrates family source scale program) (depth : Nat)
    (point : Canonical) (inside : box.Contains point)
    (x y : Fin (stageDegree box horizontal vertical scale depth + 1))
    (nearX : (box.xLower + (box.xUpper - box.xLower) *
      Grid.Unit.node (stageDegree box horizontal vertical scale depth) x - point.re) ^ 2 ≤
        Family.Integrates.sourceTolerance box horizontal vertical scale (stageBudget depth))
    (nearY : (box.yLower + (box.yUpper - box.yLower) *
      Grid.Unit.node (stageDegree box horizontal vertical scale depth) y - point.im) ^ 2 ≤
        Family.Integrates.sourceTolerance box horizontal vertical scale (stageBudget depth)) :
    (source point - source (gridPoint box (stageDegree box horizontal vertical scale depth) x y)) ^ 2 ≤
      stageBudget depth := by
  let grid := gridPoint box (stageDegree box horizontal vertical scale depth) x y
  have gridInside : box.Contains grid := gridPoint_inside box _ (stageDegree_positive _ _ _ _ _) x y
  have movement (index : Fin 2) :
      ((if index.val = 0 then point.re else point.im) -
        (if index.val = 0 then grid.re else grid.im)) ^ 2 ≤
          Family.Integrates.sourceTolerance box horizontal vertical scale (stageBudget depth) := by
    by_cases zero : index.val = 0
    · simp only [ite_eq_left zero]
      change (point.re - (box.xLower + (box.xUpper - box.xLower) *
        Grid.Unit.node (stageDegree box horizontal vertical scale depth) x)) ^ 2 ≤ _
      exact (show (point.re - (box.xLower + (box.xUpper - box.xLower) *
        Grid.Unit.node (stageDegree box horizontal vertical scale depth) x)) ^ 2 =
          (box.xLower + (box.xUpper - box.xLower) *
            Grid.Unit.node (stageDegree box horizontal vertical scale depth) x - point.re) ^ 2 by ring1).trans_le nearX
    · simp only [ite_eq_right zero]
      change (point.im - (box.yLower + (box.yUpper - box.yLower) *
        Grid.Unit.node (stageDegree box horizontal vertical scale depth) y)) ^ 2 ≤ _
      exact (show (point.im - (box.yLower + (box.yUpper - box.yLower) *
        Grid.Unit.node (stageDegree box horizontal vertical scale depth) y)) ^ 2 =
          (box.yLower + (box.yUpper - box.yLower) *
            Grid.Unit.node (stageDegree box horizontal vertical scale depth) y - point.im) ^ 2 by ring1).trans_le nearY
  exact (integrates.source_difference_sq_lt (stageBudget depth) (stageBudget_positive depth)
    point grid inside gridInside movement).le

/-- The finite near/far tail obligation for one actual stage and original box point.

The two moments use the same Bernstein weights and physical grid-point
displacements as the retained sampled polynomial. A proof of this statement
must derive the near contribution from the source oscillation modulus and
the far contribution from its finite magnitude bound. -/
def StageTail (box : Box) (horizontal vertical : Nat → Sparse Rational 2)
    (scale : Rational) (source : Canonical → Rational) (depth : Nat) (point : Canonical) : Prop :=
  let degree := stageDegree box horizontal vertical scale depth
  let xParameter := (point.re - box.xLower) * (box.xUpper - box.xLower)⁻¹
  let yParameter := (point.im - box.yLower) * (box.yUpper - box.yLower)⁻¹
  let xMoment := Fin.sumFin (fun x : Fin (degree + 1) =>
    Basis.weight degree xParameter x *
      (box.xLower + (box.xUpper - box.xLower) * Grid.Unit.node degree x - point.re) ^ 2)
  let yMoment := Fin.sumFin (fun y : Fin (degree + 1) =>
    Basis.weight degree yParameter y *
      (box.yLower + (box.yUpper - box.yLower) * Grid.Unit.node degree y - point.im) ^ 2)
  (source point - (stageData box horizontal vertical scale source depth).2.eval
      (fun index => if index.val = 0 then point.re else point.im)) ^ 2 ≤
    stageBudget depth +
      (4 * Family.Integrates.sourceMagnitude box horizontal vertical scale /
        Family.Integrates.sourceTolerance box horizontal vertical scale (stageBudget depth)) *
        (xMoment + yMoment)

/-- The actual sampled stage satisfies the finite near/far variance bound.

Both weights and displacements are evaluated on the original box; the
near bound uses the source modulus, and the far bound uses its magnitude. -/
theorem stageTail {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
    {family : PolynomialBoundary.Family (box := box) horizontal vertical}
    {source : Canonical → Rational} {scale : Rational} {program : CachedProgram}
    (integrates : Family.Integrates family source scale program) (depth : Nat)
    (point : Canonical) (inside : box.Contains point) :
    StageTail box horizontal vertical scale source depth point := by
  let degree := stageDegree box horizontal vertical scale depth
  let tx := (point.re - box.xLower) * (box.xUpper - box.xLower)⁻¹
  let ty := (point.im - box.yLower) * (box.yUpper - box.yLower)⁻¹
  let corner : Canonical := ⟨box.xLower, box.yLower⟩
  have cornerInside : box.Contains corner := ⟨le_rfl, box.x_valid, le_rfl, box.y_valid⟩
  have magnitudeNonnegative : 0 ≤ Family.Integrates.sourceMagnitude box horizontal vertical scale :=
    (Arithmetic.sq_nonneg_direct (source corner)).trans (integrates.source_sq_le corner cornerInside)
  have xUnit : 0 ≤ tx ∧ tx ≤ 1 := normalized_bounds _ _ _ box.x_valid ⟨inside.1, inside.2.1⟩
  have yUnit : 0 ≤ ty ∧ ty ≤ 1 := normalized_bounds _ _ _ box.y_valid ⟨inside.2.2.1, inside.2.2.2⟩
  have bound := TensorBound.weighted_tail
    (Basis.weight degree tx) (Basis.weight degree ty)
    (fun x => box.xLower + (box.xUpper - box.xLower) * Grid.Unit.node degree x - point.re)
    (fun y => box.yLower + (box.yUpper - box.yLower) * Grid.Unit.node degree y - point.im)
    (source point) (fun x y => source (gridPoint box degree x y))
    (Family.Integrates.sourceMagnitude box horizontal vertical scale)
    (Family.Integrates.sourceTolerance box horizontal vertical scale (stageBudget depth))
    (stageBudget depth)
    (Basis.weight_nonnegative degree tx xUnit) (Basis.weight_nonnegative degree ty yUnit)
    (Basis.sum_weight degree tx) (Basis.sum_weight degree ty)
    magnitudeNonnegative (integrates.sourceTolerance_pos _ (stageBudget_positive depth))
    (stageBudget_positive depth).le (integrates.source_sq_le point inside)
    (fun x y => integrates.source_sq_le _ (gridPoint_inside box degree
      (stageDegree_positive box horizontal vertical scale depth) x y))
    (fun x y hx hy => stage_near_grid integrates depth point inside x y hx hy)
  unfold StageTail
  change (source point - (sampledPolynomial box source degree).eval
      (fun index => if index.val = 0 then point.re else point.im)) ^ 2 ≤ _
  rw [sampledPolynomial_eval]
  exact bound

/-- The finite tail obligation and original source certificate pay the full stage residual.

The selected degree pays both physical coordinate variances. The target is
exactly the unit-scale quarter-radius, and both zero-width cases follow from
the same original-coordinate variance bounds. -/
theorem stageResidual_of_tail {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
    {family : PolynomialBoundary.Family (box := box) horizontal vertical}
    {source : Canonical → Rational} {scale : Rational} {program : CachedProgram}
    (integrates : Family.Integrates family source scale program) (depth : Nat)
    (point : Canonical) (inside : box.Contains point)
    (tail : StageTail box horizontal vertical scale source depth point) :
    (source point - (stageData box horizontal vertical scale source depth).2.eval
      (fun index => if index.val = 0 then point.re else point.im)) ^ 2 ≤
        quarterRadius 1 depth := by
  let degree := stageDegree box horizontal vertical scale depth
  let magnitude := Family.Integrates.sourceMagnitude box horizontal vertical scale
  let threshold := Family.Integrates.sourceTolerance
    box horizontal vertical scale (stageBudget depth)
  let factor := 4 * magnitude / threshold
  let xMoment := Fin.sumFin (fun x : Fin (degree + 1) =>
    Basis.weight degree ((point.re - box.xLower) * (box.xUpper - box.xLower)⁻¹) x *
      (box.xLower + (box.xUpper - box.xLower) * Grid.Unit.node degree x - point.re) ^ 2)
  let yMoment := Fin.sumFin (fun y : Fin (degree + 1) =>
    Basis.weight degree ((point.im - box.yLower) * (box.yUpper - box.yLower)⁻¹) y *
      (box.yLower + (box.yUpper - box.yLower) * Grid.Unit.node degree y - point.im) ^ 2)
  let corner : Canonical := ⟨box.xLower, box.yLower⟩
  have cornerInside : box.Contains corner := ⟨le_rfl, box.x_valid, le_rfl, box.y_valid⟩
  have magnitudeNonnegative : 0 ≤ magnitude :=
    (Arithmetic.sq_nonneg_direct (source corner)).trans
      (integrates.source_sq_le corner cornerInside)
  have thresholdPositive : 0 < threshold := integrates.sourceTolerance_pos _ (stageBudget_positive depth)
  have factorNonnegative : 0 ≤ factor := Data.Rat.Fraction.Order.Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide) magnitudeNonnegative) thresholdPositive.le
  have xBound := coordinate_variance box.xLower box.xUpper point.re box.x_valid
    ⟨inside.1, inside.2.1⟩ degree (stageDegree_positive box horizontal vertical scale depth)
  have yBound := coordinate_variance box.yLower box.yUpper point.im box.y_valid
    ⟨inside.2.2.1, inside.2.2.2⟩ degree (stageDegree_positive box horizontal vertical scale depth)
  have moments : xMoment + yMoment ≤ widthSquares box * (1 / (degree : Rational)) := by
    calc
      _ ≤ (box.xUpper - box.xLower) ^ 2 * (1 / (degree : Rational)) +
          (box.yUpper - box.yLower) ^ 2 * (1 / (degree : Rational)) :=
        Arithmetic.add_le_add_direct xBound yBound
      _ = _ := by unfold widthSquares; ring1
  have paid : factor * (xMoment + yMoment) ≤ stageBudget depth :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct moments factorNonnegative).trans
      (stageDegree_payment integrates depth)
  have doubled : stageBudget depth + stageBudget depth = quarterRadius 1 depth := by
    unfold stageBudget
    calc
      _ = (quarterRadius 1 depth / 2) * 2 := by ring1
      _ = _ := Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
  change (source point - (stageData box horizontal vertical scale source depth).2.eval
      (fun index => if index.val = 0 then point.re else point.im)) ^ 2 ≤
    stageBudget depth + factor * (xMoment + yMoment) at tail
  exact (tail.trans (Arithmetic.add_le_add_direct le_rfl paid)).trans_eq doubled

/-- Every original box point has the selected fresh-sample stage residual. -/
theorem stageResidual {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
    {family : PolynomialBoundary.Family (box := box) horizontal vertical}
    {source : Canonical → Rational} {scale : Rational} {program : CachedProgram}
    (integrates : Family.Integrates family source scale program) (depth : Nat)
    (point : Canonical) (inside : box.Contains point) :
    (source point - (stageData box horizontal vertical scale source depth).2.eval
      (fun index => if index.val = 0 then point.re else point.im)) ^ 2 ≤
        quarterRadius 1 depth :=
  stageResidual_of_tail integrates depth point inside (stageTail integrates depth point inside)

end Purelib.Geometry.Rational.Box.Bernstein

end
