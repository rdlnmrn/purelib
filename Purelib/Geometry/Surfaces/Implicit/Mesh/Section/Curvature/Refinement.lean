module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Fiber
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling.Refinement
public import Purelib.RationalFunctions.Multivariate.Bounds
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.List.Map
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Interval.Bisection.Bracket.Approximation
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Multivariate.Rational.Enclosure
import Purelib.Geometry.Surfaces.Implicit.ValueRange
import Purelib.Tactic.Ring

/-! # Finite same-fiber period variation on an original lifted mesh face

The original two-variable period expression supplies one common pair of
Horner bounds. The earlier actual clock bracket gives the displacement
allowance. Both actual denominators provide a checked squared floor.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum_eq_sum coordinateSum_weighted_sq_le)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_nonneg)
open Purelib.Data.Fin (divNat)
open Purelib.Data.List.Map (map_congr_left)
open Purelib.Data.List.Rat.Linear (sum_le sum_mul_right)
open Purelib.Data.Rat
open Fraction (Rational)
open Interval (Bounds)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {lifted : FaceLift prepared index weights}
  {first : DerivativeRanges equation (input.partition.leaves.get (divNat lifted.cell))}

set_option genInjectivity false in
/-- The retained actual period expression and its two original squared Horner bounds. -/
public structure PeriodRefinement (lifted : FaceLift prepared index weights)
    {first : DerivativeRanges equation (input.partition.leaves.get (divNat lifted.cell))}
    (jet : PolynomialJet first) where
  /-- The exact two-variable rational function on this original fiber. -/
  program : RationalFunction 2
  /-- The same original local parameters and polynomial jet define this program. -/
  program_eq : program = FiberPeriod.expression lifted jet
  /-- The retained unit-square Horner bound for the original numerator. -/
  numerator : Horner
  /-- The numerator bound uses the exact original retained numerator. -/
  numerator_eq : numerator = Sparse.Bounds.bounds program.numerator 1
  /-- The retained unit-square Horner bound for the original denominator. -/
  denominator : Horner
  /-- The denominator bound uses the exact original retained denominator. -/
  denominator_eq : denominator = Sparse.Bounds.bounds program.denominator 1

/-- Prepare the actual fiber's compact coefficient tables and their two bounds once. -/
public def preparePeriodRefinement (lifted : FaceLift prepared index weights)
    {first : DerivativeRanges equation (input.partition.leaves.get (divNat lifted.cell))}
    (jet : PolynomialJet first) : PeriodRefinement lifted jet :=
  let program := FiberPeriod.expression lifted jet
  ⟨program, rfl, Sparse.Bounds.bounds program.numerator 1, rfl, Sparse.Bounds.bounds program.denominator 1, rfl⟩

namespace PeriodRefinement

variable {jet : PolynomialJet first} {firstDepth lastDepth : Nat}

/-- Read the same original signed period density on the actual sufficiently refined sample. -/
public theorem eval_eq (saved : PeriodRefinement lifted jet) (point : lifted.CrossingSample firstDepth)
    (sufficient : lifted.interiorDepth ≤ firstDepth) (time : Rational) :
    saved.program.eval (FiberPeriod.environment point.bracket.interval.lower time) =
      Transversal.periodDensity (PolynomialJet.gradient first 2 point.point) lifted.clockDirection
        (lifted.chartTangent 0 point.bracket.interval.lower) (lifted.chartTangent 1 point.bracket.interval.lower)
        (jet.hessian 2 point.point) time := by
  rw [saved.program_eq]
  exact FiberPeriod.expression_eval point jet sufficient time

/-- The denominator of the retained program is strictly positive at the same admitted sample. -/
public theorem denominator_pos (saved : PeriodRefinement lifted jet) (point : lifted.CrossingSample firstDepth)
    (sufficient : lifted.interiorDepth ≤ firstDepth) (time : Rational) :
    0 < saved.program.denominator.eval (FiberPeriod.environment point.bracket.interval.lower time) := by
  rw [saved.program_eq, FiberPeriod.denominator_eval point jet time]
  have interior := point.clock_interior sufficient
  exact Transversal.periodDenominator_pos _ _ _ _ time (point.gradient_dot_clockDirection_pos first sufficient).ne'
    (lifted.chartFrame_ne_zero _ interior.1 interior.2)

/-- A genuine common squared floor is the lesser of the two actual squared sample denominators. -/
public def squaredFloor (saved : PeriodRefinement lifted jet) (initial : lifted.CrossingSample firstDepth)
    (last : lifted.CrossingSample lastDepth) (time : Rational) : Rational :=
  min ((saved.program.denominator.eval (FiberPeriod.environment initial.bracket.interval.lower time)) ^ 2)
    ((saved.program.denominator.eval (FiberPeriod.environment last.bracket.interval.lower time)) ^ 2)

/-- Both sufficiently refined actual brackets provide a strictly positive computed floor. -/
public theorem squaredFloor_pos (saved : PeriodRefinement lifted jet) (initial : lifted.CrossingSample firstDepth)
    (last : lifted.CrossingSample lastDepth) (firstSufficient : lifted.interiorDepth ≤ firstDepth)
    (lastSufficient : lifted.interiorDepth ≤ lastDepth) (time : Rational) :
    0 < saved.squaredFloor initial last time := by
  unfold squaredFloor
  exact Basic.lt_min (Arithmetic.exact_rational_sq_pos (saved.denominator_pos initial firstSufficient time).ne')
    (Arithmetic.exact_rational_sq_pos (saved.denominator_pos last lastSufficient time).ne')

/-- The original Horner quotient law pays the actual same-fiber change from any checked common floor.

Both readings use the same actual auxiliary tag. The retained bracket's
geometric allowance accounts for the only variable that changes.
-/
public theorem gap_sq_le_of_floor (saved : PeriodRefinement lifted jet) (initial : lifted.CrossingSample firstDepth)
    (last : lifted.CrossingSample lastDepth) (ordered : firstDepth ≤ lastDepth)
    (time : Rational) (timeInside : 0 ≤ time ∧ time ≤ 1) (floor : Rational) (floorPositive : 0 < floor)
    (firstFloor : floor ≤ (saved.program.denominator.eval
      (FiberPeriod.environment initial.bracket.interval.lower time)) ^ 2)
    (lastFloor : floor ≤ (saved.program.denominator.eval
      (FiberPeriod.environment last.bracket.interval.lower time)) ^ 2) :
    (saved.program.eval (FiberPeriod.environment last.bracket.interval.lower time) -
      saved.program.eval (FiberPeriod.environment initial.bracket.interval.lower time)) ^ 2 ≤
      Quotient.differenceBound saved.numerator saved.denominator floor *
        quarterRadius (lifted.crossing.interval.width ^ 2) firstDepth := by
  let firstEnv := FiberPeriod.environment initial.bracket.interval.lower time
  let lastEnv := FiberPeriod.environment last.bracket.interval.lower time
  let allowance := quarterRadius (lifted.crossing.interval.width ^ 2) firstDepth
  have nonnegative : 0 ≤ allowance := quarterRadius_nonneg (Arithmetic.sq_nonneg_direct _) firstDepth
  have unitSq (value : Rational) (lower : 0 ≤ value) (upper : value ≤ 1) : value ^ 2 ≤ 1 :=
    (Arithmetic.pow_le_pow_direct lower upper 2).trans_eq (by decide +kernel)
  have unit (clock : Rational) (inside : 0 ≤ clock ∧ clock ≤ 1) (coordinate : Fin 2) :
      FiberPeriod.environment clock time coordinate ^ 2 ≤ 1 := by
    have slots : ∀ axis : Fin 2, axis = 0 ∨ axis = 1 := by decide +kernel
    rcases slots coordinate with rfl | rfl
    · rw [FiberPeriod.environment_clock]
      exact unitSq clock inside.1 inside.2
    · rw [FiberPeriod.environment_auxiliary]
      exact unitSq time timeInside.1 timeInside.2
  have gap (coordinate : Fin 2) : (lastEnv coordinate - firstEnv coordinate) ^ 2 ≤ allowance := by
    have slots : ∀ axis : Fin 2, axis = 0 ∨ axis = 1 := by decide +kernel
    rcases slots coordinate with rfl | rfl
    · change (FiberPeriod.environment last.bracket.interval.lower time 0 -
        FiberPeriod.environment initial.bracket.interval.lower time 0) ^ 2 ≤ allowance
      rw [FiberPeriod.environment_clock, FiberPeriod.environment_clock]
      exact initial.clock_gap_sq_le last ordered
    · change (FiberPeriod.environment last.bracket.interval.lower time 1 -
        FiberPeriod.environment initial.bracket.interval.lower time 1) ^ 2 ≤ allowance
      rw [FiberPeriod.environment_auxiliary, FiberPeriod.environment_auxiliary, sub_self, zero_pow (by decide)]
      exact nonnegative
  exact RationalFunction.difference_sq_le saved.program 1 allowance (by decide +kernel) nonnegative
    saved.numerator saved.denominator saved.numerator_eq saved.denominator_eq floor floorPositive lastEnv firstEnv
    lastFloor firstFloor (unit _ last.clock) (unit _ initial.clock) gap

/-- The original earlier spatial bracket and the exact fixed auxiliary tag form the denominator domain. -/
private def denominatorDomain (initial : lifted.CrossingSample firstDepth) (time : Rational) :
    Fin 2 → Bounds :=
  Fin.cases initial.bracket.interval (fun _ => ⟨time, time, Basic.le_refl time⟩)

/-- Enclose the true denominator on the whole earlier spatial bracket at the same auxiliary tag. -/
public def denominatorWindow (saved : PeriodRefinement lifted jet) (initial : lifted.CrossingSample firstDepth)
    (time : Rational) : Bounds :=
  saved.program.denominator.enclose (denominatorDomain initial time)

/-- The exact auxiliary reading on an enclosed spatial clock belongs to the same denominator window. -/
private theorem denominatorWindow_contains (saved : PeriodRefinement lifted jet)
    (initial : lifted.CrossingSample firstDepth) (clock time : Rational)
    (clockInside : initial.bracket.interval.Contains clock) :
    (saved.denominatorWindow initial time).Contains
      (saved.program.denominator.eval (FiberPeriod.environment clock time)) := by
  apply saved.program.denominator.eval_mem_enclose (denominatorDomain initial time)
  intro coordinate
  have slots : ∀ axis : Fin 2, axis = 0 ∨ axis = 1 := by decide +kernel
  rcases slots coordinate with rfl | rfl
  · rw [FiberPeriod.environment_clock]
    exact clockInside
  · rw [FiberPeriod.environment_auxiliary]
    exact ⟨Basic.le_refl time, Basic.le_refl time⟩

/-- A successful earlier denominator-window sign gives one rate for every later actual bracket.

The sign can be computed with the existing interval sign check. This
theorem uses the same earlier window at every later depth.
-/
public theorem gap_sq_le_of_window (saved : PeriodRefinement lifted jet) (initial : lifted.CrossingSample firstDepth)
    (last : lifted.CrossingSample lastDepth) (ordered : firstDepth ≤ lastDepth)
    (time : Rational) (timeInside : 0 ≤ time ∧ time ≤ 1)
    (signed : StrictSign (saved.denominatorWindow initial time)) :
    (saved.program.eval (FiberPeriod.environment last.bracket.interval.lower time) -
      saved.program.eval (FiberPeriod.environment initial.bracket.interval.lower time)) ^ 2 ≤
      Quotient.differenceBound saved.numerator saved.denominator (signed.margin ^ 2) *
        quarterRadius (lifted.crossing.interval.width ^ 2) firstDepth := by
  have nested := lifted.crossing.refine_latest_refines_between ordered
  rw [← initial.bracket_eq, ← last.bracket_eq] at nested
  have pay (clock : Rational) (inside : initial.bracket.interval.Contains clock) :
      signed.margin ^ 2 ≤ (saved.program.denominator.eval (FiberPeriod.environment clock time)) ^ 2 := by
    have covered := saved.denominatorWindow_contains initial clock time inside
    have bounded := Arithmetic.pow_le_pow_direct signed.margin_pos.le (signed.margin_le_abs covered) 2
    rw [Purelib.Data.Rat.Bounds.Abs.abs_sq_direct] at bounded
    exact bounded
  exact saved.gap_sq_le_of_floor initial last ordered time timeInside (signed.margin ^ 2)
    (Arithmetic.exact_rational_sq_pos signed.margin_pos.ne')
    (pay initial.bracket.interval.lower ⟨Basic.le_refl _, initial.bracket.interval.valid⟩)
    (pay last.bracket.interval.lower ⟨nested.1, last.bracket.interval.valid.trans nested.2⟩)

/-- Two actual sufficiently refined samples have a computed finite signed-period difference allowance.

The expression is identified with both original curvature readings on
their retained brackets. The computed floor certifies these two readings.
-/
public theorem gap_sq_le (saved : PeriodRefinement lifted jet) (initial : lifted.CrossingSample firstDepth)
    (last : lifted.CrossingSample lastDepth) (ordered : firstDepth ≤ lastDepth)
    (sufficient : lifted.interiorDepth ≤ firstDepth) (time : Rational) (timeInside : 0 ≤ time ∧ time ≤ 1) :
    let firstValue := Transversal.periodDensity (PolynomialJet.gradient first 2 initial.point) lifted.clockDirection
      (lifted.chartTangent 0 initial.bracket.interval.lower) (lifted.chartTangent 1 initial.bracket.interval.lower)
      (jet.hessian 2 initial.point) time
    let lastValue := Transversal.periodDensity (PolynomialJet.gradient first 2 last.point) lifted.clockDirection
      (lifted.chartTangent 0 last.bracket.interval.lower) (lifted.chartTangent 1 last.bracket.interval.lower)
      (jet.hessian 2 last.point) time
    (lastValue - firstValue) ^ 2 ≤ Quotient.differenceBound saved.numerator saved.denominator
      (saved.squaredFloor initial last time) * quarterRadius (lifted.crossing.interval.width ^ 2) firstDepth := by
  have lastSufficient := sufficient.trans ordered
  have paid := saved.gap_sq_le_of_floor initial last ordered time timeInside (saved.squaredFloor initial last time)
    (saved.squaredFloor_pos initial last sufficient lastSufficient time)
    (Basic.min_le_left _ _) (Basic.min_le_right _ _)
  rw [saved.eval_eq last lastSufficient time, saved.eval_eq initial sufficient time] at paid
  exact paid

/-- Compute the rate on the same actual original quarter tags with their exact signed lengths. -/
public def quarterRate (saved : PeriodRefinement lifted jet) (initial : lifted.CrossingSample firstDepth)
    (last : lifted.CrossingSample lastDepth) (quarter : QuarterPeriod.Quadrature) : Rational :=
  Cell.taggedReading quarter.cells (fun time =>
    Quotient.differenceBound saved.numerator saved.denominator (saved.squaredFloor initial last time))

/-- The actual unnormalized quarter grid uses total weight one. -/
private theorem quarterMass (quarter : QuarterPeriod.Quadrature) :
    (quarter.cells.map Cell.signedLength).sum = 1 := by
  have bounded := quarter.chain.taggedReading_bounds quarter.ordered (fun _ => (1 : Rational))
    (fun _ _ => ⟨Basic.le_refl _, Basic.le_refl _⟩)
  rw [show ((1 : Rational) - 0) * 1 = 1 by decide +kernel] at bounded
  have reading := Basic.le_antisymm _ _ bounded.2 bounded.1
  calc
    _ = Cell.taggedReading quarter.cells (fun _ => 1) :=
      congrArg List.sum (map_congr_left (fun cell _ => (mul_one cell.signedLength).symm))
    _ = 1 := reading

/-- The same actual quarter fold transfers its per-tag rates to the total squared change.

The same two retained crossing samples supply every auxiliary term.
The original nonnegative quarter weights sum to one, so the squared
variation is the weighted sum of the already paid per-tag variations.
-/
public theorem quarter_gap_sq_le (saved : PeriodRefinement lifted jet)
    (initial : lifted.CrossingSample firstDepth) (last : lifted.CrossingSample lastDepth)
    (ordered : firstDepth ≤ lastDepth) (sufficient : lifted.interiorDepth ≤ firstDepth)
    (quarter : QuarterPeriod.Quadrature) :
    (Cell.taggedReading quarter.cells (fun time =>
        saved.program.eval (FiberPeriod.environment last.bracket.interval.lower time)) -
      Cell.taggedReading quarter.cells (fun time =>
        saved.program.eval (FiberPeriod.environment initial.bracket.interval.lower time))) ^ 2 ≤
      saved.quarterRate initial last quarter * quarterRadius (lifted.crossing.interval.width ^ 2) firstDepth := by
  let earlyRead := fun time => saved.program.eval (FiberPeriod.environment initial.bracket.interval.lower time)
  let lastRead := fun time => saved.program.eval (FiberPeriod.environment last.bracket.interval.lower time)
  let difference := fun time => lastRead time - earlyRead time
  let allowance := quarterRadius (lifted.crossing.interval.width ^ 2) firstDepth
  let rate := fun time => Quotient.differenceBound saved.numerator saved.denominator
    (saved.squaredFloor initial last time)
  have nonnegative (cell : Cell) (member : cell ∈ quarter.cells) :
      0 ≤ cell.signedLength := Arithmetic.sub_nonneg_direct (quarter.ordered cell member)
  have difference_eq : Cell.taggedReading quarter.cells difference =
      Cell.taggedReading quarter.cells lastRead - Cell.taggedReading quarter.cells earlyRead := by
    calc
      _ = Cell.taggedReading quarter.cells (fun time => -(1 : Rational) * earlyRead time + lastRead time) :=
        Cell.taggedReading_congr _ (fun cell _ => by change lastRead cell.start - earlyRead cell.start = _; ring1)
      _ = -(1 : Rational) * Cell.taggedReading quarter.cells earlyRead + Cell.taggedReading quarter.cells lastRead :=
        Cell.taggedReading_linear _ _ _ _
      _ = _ := by ring1
  have weighted := coordinateSum_weighted_sq_le quarter.cells Cell.signedLength
    (fun cell => difference cell.start) nonnegative
  simp only [coordinateSum_eq_sum, quarterMass quarter, one_mul] at weighted
  change (Cell.taggedReading quarter.cells difference) ^ 2 ≤ _ at weighted
  rw [difference_eq] at weighted
  have bounded (cell : Cell) (member : cell ∈ quarter.cells) :
      difference cell.start ^ 2 ≤ rate cell.start * allowance := by
    have floor := saved.squaredFloor_pos initial last sufficient (sufficient.trans ordered) cell.start
    exact saved.gap_sq_le_of_floor initial last ordered cell.start (quarter.contained member).1
      (saved.squaredFloor initial last cell.start) floor (Basic.min_le_left _ _) (Basic.min_le_right _ _)
  calc
    _ ≤ (quarter.cells.map (fun cell => cell.signedLength * difference cell.start ^ 2)).sum := weighted
    _ ≤ (quarter.cells.map (fun cell => (cell.signedLength * rate cell.start) * allowance)).sum := by
      apply sum_le _ _ quarter.cells
      intro cell member
      rw [mul_assoc]
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct (bounded cell member) (nonnegative cell member)
    _ = _ := sum_mul_right (fun cell => cell.signedLength * rate cell.start) allowance quarter.cells

/-- The same payment applies to retained period evaluators from actual face samples.

The two supplied functions are the existing cache readbacks for these
specific crossings. Their original quarter sums are compared directly.
-/
public theorem cachedQuarter_gap_sq_le (saved : PeriodRefinement lifted jet)
    (initial : lifted.CrossingSample firstDepth) (last : lifted.CrossingSample lastDepth)
    (ordered : firstDepth ≤ lastDepth) (sufficient : lifted.interiorDepth ≤ firstDepth)
    (quarter : QuarterPeriod.Quadrature) (initialRead lastRead : Rational → Rational)
    (initialEq : ∀ time, initialRead time =
      Transversal.periodDensity (PolynomialJet.gradient first 2 initial.point) lifted.clockDirection
        (lifted.chartTangent 0 initial.bracket.interval.lower)
        (lifted.chartTangent 1 initial.bracket.interval.lower) (jet.hessian 2 initial.point) time)
    (lastEq : ∀ time, lastRead time =
      Transversal.periodDensity (PolynomialJet.gradient first 2 last.point) lifted.clockDirection
        (lifted.chartTangent 0 last.bracket.interval.lower)
        (lifted.chartTangent 1 last.bracket.interval.lower) (jet.hessian 2 last.point) time) :
    (Cell.taggedReading quarter.cells lastRead - Cell.taggedReading quarter.cells initialRead) ^ 2 ≤
      saved.quarterRate initial last quarter * quarterRadius (lifted.crossing.interval.width ^ 2) firstDepth := by
  have firstRead := Cell.taggedReading_congr quarter.cells (first := initialRead)
    (last := fun time => saved.program.eval (FiberPeriod.environment initial.bracket.interval.lower time))
    (fun cell _ => (initialEq cell.start).trans (saved.eval_eq initial sufficient cell.start).symm)
  have laterRead := Cell.taggedReading_congr quarter.cells (first := lastRead)
    (last := fun time => saved.program.eval (FiberPeriod.environment last.bracket.interval.lower time))
    (fun cell _ => (lastEq cell.start).trans (saved.eval_eq last (sufficient.trans ordered) cell.start).symm)
  rw [firstRead, laterRead]
  exact saved.quarter_gap_sq_le initial last ordered sufficient quarter

end PeriodRefinement
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
