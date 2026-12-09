module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip
import Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic
public import Purelib.Data.Vector.Dependent
import Purelib.RationalFunctions.Multivariate.Restriction
public import Purelib.Polynomial.Ascending.Rational.Dense
import Purelib.Polynomial.Multivariate.Rational.Integral
import Purelib.Polynomial.Dense.Rational.Sign.Interval.Uniform
import Purelib.Algebra.Semiring.Normalization
import Purelib.Geometry.Rational.Box.Boundary.Curve.Cover
public import Purelib.Data.Rat.Interval.Bisection
public import Purelib.Data.Rat.Interval.Radius
public import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Search
import Purelib.Data.Rat.List.Minimum
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Finite admission of the original graph-strip expressions -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Polynomial
open Purelib.Polynomial.Ascending
open Dense.Basic (DensePolynomial)
open Dense.Rational.Basic (CoordinatePolynomial)
open Dense.Rational.Bounds
open Dense.Rational.Sign.Interval.Basic (Certificate)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

/-- The independent polynomial obligations on the original horizontal axis. -/
public inductive Obligation
  /-- The original lower ordinate denominator has no zero. -/
  | lowerDomain
  /-- The original upper ordinate denominator has no zero. -/
  | upperDomain
  /-- The lower ordinate is strictly below the upper ordinate. -/
  | order
  deriving DecidableEq

namespace Obligation

/-- List every original obligation in domain-before-order order. -/
@[expose] public def all : List Obligation := [.lowerDomain, .upperDomain, .order]

/-- Every obligation appears in the original displayed list. -/
public theorem mem_all (obligation : Obligation) : obligation ∈ all := by
  cases obligation
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))

end Obligation

namespace Preparation

/-- The scalar table read on the original horizontal line. -/
private abbrev dense := Rational.Dense.toDense

/-- Restrict the original sparse table to the axis, with its exact original evaluation. -/
private theorem axis_eval (polynomial : Sparse Rational 2) (x : Rational) :
    (dense (polynomial.horizontal 0)).eval x = polynomial.eval (environment ⟨x, 0⟩) := by
  have read := congrArg Canonical.re (Sparse.horizontal_eval 0 x polynomial)
  change (Ascending.Rational.GaussianEvaluation.eval (polynomial.horizontal 0)
    (Gaussian.RationalEmbedding.ComplexLog.scalar x)).re = _ at read
  rewrite [Ascending.Rational.GaussianEvaluation.eval_scalar] at read
  exact (Rational.Dense.eval _ _).trans read

/-- The original denominator-cleared height polynomial with the denominator product squared. -/
public def orderTable (lowerNum lowerDen upperNum upperDen : CoordinatePolynomial) : CoordinatePolynomial :=
  (upperNum * lowerDen - lowerNum * upperDen) * (upperDen * lowerDen)

set_option genInjectivity false in
/-- Restricted dense numerator and denominator tables for one ordinate rational function on the axis. -/
public structure OrdinateTables (expression : RationalFunction 2) where
  /-- Original numerator on the axis. -/
  numerator : CoordinatePolynomial
  /-- Original denominator on the axis. -/
  denominator : CoordinatePolynomial
  /-- Exact original numerator restriction. -/
  numerator_eq : numerator = Rational.Dense.toDense (expression.numerator.horizontal 0)
  /-- Exact original denominator restriction. -/
  denominator_eq : denominator = Rational.Dense.toDense (expression.denominator.horizontal 0)

set_option genInjectivity false in
/-- Restrict the same original ordinate numerator and denominator expressions to the original axis once.

The four dense tables retain exact equations to the original sparse
tables. A fifth table clears the sign of the denominator product in the
graph-order inequality.
-/
public structure Tables (strip : GraphStrip) where
  /-- Restricted lower ordinate numerator and denominator tables. -/
  lower : OrdinateTables strip.lower
  /-- Restricted upper ordinate numerator and denominator tables. -/
  upper : OrdinateTables strip.upper
  /-- Original denominator-cleared height table. -/
  height : CoordinatePolynomial
  /-- Exact construction from the four retained tables. -/
  height_eq : height = orderTable lower.numerator lower.denominator upper.numerator upper.denominator

namespace Tables

/-- Compute each original restricted table once, then clear the original height quotient. -/
public def ofStrip (strip : GraphStrip) : Tables strip :=
  let lower := strip.lower.horizontal 0
  let upper := strip.upper.horizontal 0
  let lowerNum := dense lower.numerator
  let lowerDen := dense lower.denominator
  let upperNum := dense upper.numerator
  let upperDen := dense upper.denominator
  ⟨⟨lowerNum, lowerDen, rfl, rfl⟩, ⟨upperNum, upperDen, rfl, rfl⟩,
    orderTable lowerNum lowerDen upperNum upperDen, rfl⟩

variable {strip : GraphStrip}

/-- Original lower numerator on the axis. -/
public abbrev lowerNum (tables : Tables strip) : CoordinatePolynomial := tables.lower.numerator

/-- Original lower denominator on the axis. -/
public abbrev lowerDen (tables : Tables strip) : CoordinatePolynomial := tables.lower.denominator

/-- Original upper numerator on the axis. -/
public abbrev upperNum (tables : Tables strip) : CoordinatePolynomial := tables.upper.numerator

/-- Original upper denominator on the axis. -/
public abbrev upperDen (tables : Tables strip) : CoordinatePolynomial := tables.upper.denominator

/-- Exact original lower numerator restriction. -/
public theorem lowerNum_eq (tables : Tables strip) :
    tables.lowerNum = Rational.Dense.toDense (strip.lower.numerator.horizontal 0) :=
  tables.lower.numerator_eq

/-- Exact original lower denominator restriction. -/
public theorem lowerDen_eq (tables : Tables strip) :
    tables.lowerDen = Rational.Dense.toDense (strip.lower.denominator.horizontal 0) :=
  tables.lower.denominator_eq

/-- Exact original upper numerator restriction. -/
public theorem upperNum_eq (tables : Tables strip) :
    tables.upperNum = Rational.Dense.toDense (strip.upper.numerator.horizontal 0) :=
  tables.upper.numerator_eq

/-- Exact original upper denominator restriction. -/
public theorem upperDen_eq (tables : Tables strip) :
    tables.upperDen = Rational.Dense.toDense (strip.upper.denominator.horizontal 0) :=
  tables.upper.denominator_eq

/-- Select the original polynomial attached to this obligation. -/
@[expose] public def polynomial (tables : Tables strip) : Obligation → CoordinatePolynomial
  | .lowerDomain => tables.lowerDen
  | .upperDomain => tables.upperDen
  | .order => tables.height

/-- The original lower denominator table reads the lower rational expression at the same point. -/
public theorem lowerDen_eval (tables : Tables strip) (x : Rational) :
    tables.lowerDen.eval x = strip.lower.denominator.eval (environment ⟨x, 0⟩) :=
  (congrArg (fun p : CoordinatePolynomial => p.eval x) tables.lowerDen_eq).trans (axis_eval _ _)

/-- The original upper denominator table reads the upper rational expression at the same point. -/
public theorem upperDen_eval (tables : Tables strip) (x : Rational) :
    tables.upperDen.eval x = strip.upper.denominator.eval (environment ⟨x, 0⟩) :=
  (congrArg (fun p : CoordinatePolynomial => p.eval x) tables.upperDen_eq).trans (axis_eval _ _)

/-- After both domain checks the cleared height is the actual height times the positive product square. -/
public theorem height_eval (tables : Tables strip) (x : Rational)
    (lower : tables.lowerDen.eval x ≠ 0) (upper : tables.upperDen.eval x ≠ 0) :
    tables.height.eval x =
      (strip.upperAt x - strip.lowerAt x) * (tables.upperDen.eval x * tables.lowerDen.eval x) ^ 2 := by
  let ld := tables.lowerDen.eval x
  let ud := tables.upperDen.eval x
  let ln := tables.lowerNum.eval x
  let un := tables.upperNum.eval x
  have lowNum : ln = strip.lower.numerator.eval (environment ⟨x, 0⟩) :=
    (congrArg (fun p : CoordinatePolynomial => p.eval x) tables.lowerNum_eq).trans (axis_eval _ _)
  have highNum : un = strip.upper.numerator.eval (environment ⟨x, 0⟩) :=
    (congrArg (fun p : CoordinatePolynomial => p.eval x) tables.upperNum_eq).trans (axis_eval _ _)
  have lowRead : strip.lowerAt x = ln / ld := by
    change strip.lower.numerator.eval _ / strip.lower.denominator.eval _ = _
    rw [← lowNum, ← tables.lowerDen_eval]
  have highRead : strip.upperAt x = un / ud := by
    change strip.upper.numerator.eval _ / strip.upper.denominator.eval _ = _
    rw [← highNum, ← tables.upperDen_eval]
  rw [tables.height_eq, orderTable, DensePolynomial.eval_mul, DensePolynomial.eval_sub,
    DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_mul, highRead, lowRead]
  change (un * ld - ln * ud) * (ud * ld) = (un / ud - ln / ld) * (ud * ld) ^ 2
  have first : (un / ud) * (ud * ld) = un * ld := by
    calc
      _ = ((un / ud) * ud) * ld := by ring1
      _ = _ := by rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ upper]
  have last : (ln / ld) * (ud * ld) = ln * ud := by
    calc
      _ = ((ln / ld) * ld) * ud := by ring1
      _ = _ := by rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ lower]
  calc
    _ = ((un / ud) * (ud * ld) - (ln / ld) * (ud * ld)) * (ud * ld) := by rw [first, last]
    _ = _ := by ring1

/-- Positivity of the original cleared height is exactly strict graph order when both ordinates are defined. -/
public theorem height_pos_iff (tables : Tables strip) (x : Rational)
    (lower : tables.lowerDen.eval x ≠ 0) (upper : tables.upperDen.eval x ≠ 0) :
    0 < tables.height.eval x ↔ strip.lowerAt x < strip.upperAt x := by
  have square := Arithmetic.exact_rational_sq_pos (Rat.Fraction.Field.mul_ne_zero_direct upper lower)
  rw [tables.height_eval x lower upper]
  constructor
  · intro positive
    apply Arithmetic.lt_of_sub_pos_direct
    exact Arithmetic.pos_of_mul_pos_right_direct (positive.trans_eq (Rat.Fraction.Field.mul_comm _ _)) square.le
  · intro ordered
    exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct ordered) square

end Tables


open Rat.Interval (Bounds)
open Rat.Interval.Bisection (parts parts_subset)
open Rat.Interval.Radius (sampleRadiusSq)
open Purelib.Geometry.Rational.Box.Boundary.Curve (parts_cover)
open Data.List

/-- The same three scalar entries read at their original abscissa. -/
public abbrev Readings {strip : GraphStrip} (tables : Tables strip) (x : Rational) :=
  {value : Obligation → Rational // ∀ obligation, value obligation = (tables.polynomial obligation).eval x}

/-- Materialize all three original sample values before the finite tests read them. -/
private def read {strip : GraphStrip} (tables : Tables strip) (x : Rational) : Readings tables x :=
  let lower := tables.lowerDen.eval x
  let upper := tables.upperDen.eval x
  let height := tables.height.eval x
  ⟨(fun | .lowerDomain => lower | .upperDomain => upper | .order => height), fun flag => by cases flag <;> rfl⟩

/-- The same three root coefficient moduli used by all cells. -/
public abbrev Slopes {strip : GraphStrip} (tables : Tables strip) :=
  {value : Obligation → Rational //
    ∀ flag, value flag = Lipschitz.denseEvalSqLipschitzBound (tables.polynomial flag) strip.horizontal}

/-- Bind the three original root slope values once, outside the finite cell traversal. -/
private def slopes {strip : GraphStrip} (tables : Tables strip) : Slopes tables :=
  let lower := Lipschitz.denseEvalSqLipschitzBound tables.lowerDen strip.horizontal
  let upper := Lipschitz.denseEvalSqLipschitzBound tables.upperDen strip.horizontal
  let height := Lipschitz.denseEvalSqLipschitzBound tables.height strip.horizontal
  ⟨(fun | .lowerDomain => lower | .upperDomain => upper | .order => height), fun flag => by cases flag <;> rfl⟩

set_option genInjectivity false in
/-- A genuine failure at an actual rational point in the declared original horizontal domain. -/
public inductive Violation (strip : GraphStrip)
  /-- The actual lower ordinate denominator vanishes at this point. -/
  | lowerPole (x : Rational) (inside : strip.horizontal.Contains x)
      (zero : strip.lower.denominator.eval (environment ⟨x, 0⟩) = 0)
  /-- The actual upper ordinate denominator vanishes at this point. -/
  | upperPole (x : Rational) (inside : strip.horizontal.Contains x)
      (zero : strip.upper.denominator.eval (environment ⟨x, 0⟩) = 0)
  /-- Both ordinates are defined and the original closed order is reversed or equal. -/
  | order (x : Rational) (inside : strip.horizontal.Contains x)
      (lower : strip.lower.Defined (environment ⟨x, 0⟩))
      (upper : strip.upper.Defined (environment ⟨x, 0⟩))
      (nonpositive : strip.upperAt x ≤ strip.lowerAt x)

/-- An actual original rational violation excludes regularity of the same strip. -/
public theorem Violation.not_regular {strip : GraphStrip} (witness : Violation strip) : ¬ strip.Regular := by
  intro regular
  cases witness with
  | lowerPole x inside zero => exact regular.lowerDefined x inside zero
  | upperPole x inside zero => exact regular.upperDefined x inside zero
  | order x inside _ _ reversed => exact (regular.ordered x inside).2 reversed

/-- Check the two original denominator readings before interpreting the original order sample. -/
private def violationAt {strip : GraphStrip} {tables : Tables strip} {x : Rational}
    (values : Readings tables x) (inside : strip.horizontal.Contains x) : Option (Violation strip) :=
  if lower : values.val .lowerDomain = 0 then
    some (.lowerPole x inside ((tables.lowerDen_eval x).symm.trans
      ((values.property .lowerDomain).symm.trans lower)))
  else if upper : values.val .upperDomain = 0 then
    some (.upperPole x inside ((tables.upperDen_eval x).symm.trans
      ((values.property .upperDomain).symm.trans upper)))
  else if ordered : 0 < values.val .order then none
  else
    have left : tables.lowerDen.eval x ≠ 0 := fun zero => lower ((values.property .lowerDomain).trans zero)
    have right : tables.upperDen.eval x ≠ 0 := fun zero => upper ((values.property .upperDomain).trans zero)
    have notOrdered : ¬ strip.lowerAt x < strip.upperAt x := fun strict =>
      ordered (((tables.height_pos_iff x left right).mpr strict).trans_eq (values.property .order).symm)
    some (.order x inside (fun zero => left ((tables.lowerDen_eval x).trans zero))
      (fun zero => right ((tables.upperDen_eval x).trans zero))
      (Arithmetic.le_of_not_gt_direct notOrdered))

/-- Test an explicitly proposed rational sample in the original domain.

The output retains the same original three readings and any witnessed
domain or order violation. Absence of a violation is only a sample test.
-/
public def checkAt {strip : GraphStrip} (tables : Tables strip) (x : Rational)
    (inside : strip.horizontal.Contains x) : Readings tables x × Option (Violation strip) :=
  let values := read tables x
  (values, violationAt values inside)

set_option genInjectivity false in
/-- One original cell retains both actual endpoint readings and the allowance for variation from its left endpoint. -/
public structure Cell {strip : GraphStrip} (tables : Tables strip) (moduli : Slopes tables) (interval : Bounds) where
  /-- All three original scalar readings at the left endpoint. -/
  left : Readings tables interval.lower
  /-- All three original scalar readings at the right endpoint. -/
  right : Readings tables interval.upper
  /-- The actual squared width around the original left endpoint. -/
  radiusSq : Rational
  /-- The cached radius has its original interval equation. -/
  radiusSq_eq : radiusSq = sampleRadiusSq interval interval.lower
  /-- The original root slopes charge variation using the same actual cell. -/
  variation : Obligation → Rational
  /-- Each allowance is the original coefficient bound times that same squared radius. -/
  variation_eq : ∀ flag, variation flag = moduli.val flag * radiusSq

namespace Cell

variable {strip : GraphStrip} {tables : Tables strip} {moduli : Slopes tables} {interval : Bounds}

/-- Retain both actual endpoint readings and the original obligation-specific allowances. -/
private def ofInterval (tables : Tables strip) (moduli : Slopes tables) (interval : Bounds) :
    Cell tables moduli interval :=
  let radius := sampleRadiusSq interval interval.lower
  let lower := moduli.val .lowerDomain * radius
  let upper := moduli.val .upperDomain * radius
  let height := moduli.val .order * radius
  ⟨read tables interval.lower, read tables interval.upper, radius, rfl,
    (fun | .lowerDomain => lower | .upperDomain => upper | .order => height),
    fun flag => by cases flag <;> rfl⟩

/-- Each obligation pays a strict original sample margin, and order also pays positive sample sign. -/
@[expose] public def Paid (cell : Cell tables moduli interval) (flag : Obligation) : Prop :=
  cell.variation flag < cell.left.val flag ^ 2 ∧ (flag = .order → 0 < cell.left.val flag)

/-- Each finite margin and its sign check are decidable. -/
public instance (cell : Cell tables moduli interval) (flag : Obligation) : Decidable (cell.Paid flag) := by
  unfold Paid
  infer_instance

/-- Adopt the admitted coefficient variation certificate without another sample or coefficient fold. -/
private def certificate (cell : Cell tables moduli interval) (flag : Obligation)
    (refines : interval.Refines strip.horizontal) (paid : cell.Paid flag) :
    Certificate (tables.polynomial flag) interval :=
  Certificate.ofRefinedSample interval.lower (cell.left.val flag) (moduli.val flag) cell.radiusSq
    (cell.left.property flag) (moduli.property flag) ⟨le_rfl, interval.valid⟩ refines
    (cell.radiusSq_eq.symm.le) ((cell.variation_eq flag).symm.trans_lt paid.1)

/-- A uniform squared floor computed from the original cached sample and variation. -/
private def squareFloor (cell : Cell tables moduli interval) (flag : Obligation) : Rational :=
  let sample := cell.left.val flag ^ 2
  (sample - cell.variation flag) ^ 2 / (4 * sample)

/-- The accepted original margin makes the same cell's numerical floor positive. -/
private theorem squareFloor_pos (cell : Cell tables moduli interval) (flag : Obligation) (paid : cell.Paid flag) :
    0 < cell.squareFloor flag := by
  have nonnegative : 0 ≤ cell.variation flag := by
    rw [cell.variation_eq, moduli.property]
    exact Arithmetic.mul_nonneg_direct
      (Lipschitz.denseHornerSqBounds_nonneg (tables.polynomial flag) strip.horizontal).2
      (((Arithmetic.sq_nonneg_direct _).trans (Basic.le_max_left _ _)).trans_eq cell.radiusSq_eq.symm)
  have gap := Arithmetic.sub_pos_direct paid.1
  have sample := nonnegative.trans_lt paid.1
  exact Field.div_pos_direct (Arithmetic.exact_rational_sq_pos gap.ne')
    (Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 4) sample)

/-- The cached squared gap pays the same original point in the certified cell. -/
private theorem squareFloor_le (cell : Cell tables moduli interval) (flag : Obligation) (paid : cell.Paid flag)
    (refines : interval.Refines strip.horizontal) {x : Rational} (inside : interval.Contains x) :
    cell.squareFloor flag ≤ (tables.polynomial flag).eval x ^ 2 := by
  let sample := cell.left.val flag
  let variation := cell.variation flag
  let value := (tables.polynomial flag).eval x
  have slopeNonnegative : 0 ≤ moduli.val flag := by
    rw [moduli.property]
    exact (Lipschitz.denseHornerSqBounds_nonneg (tables.polynomial flag) strip.horizontal).2
  have first : strip.horizontal.Contains interval.lower := ⟨refines.1, interval.valid.trans refines.2⟩
  have point : strip.horizontal.Contains x := ⟨refines.1.trans inside.1, inside.2.trans refines.2⟩
  have radius := (Rat.Interval.Radius.sub_sq_le_sampleRadiusSq interval
    (sample := interval.lower) (x := x) inside).trans_eq cell.radiusSq_eq.symm
  have difference : (value - sample) ^ 2 ≤ variation := by
    change ((tables.polynomial flag).eval x - cell.left.val flag) ^ 2 ≤ cell.variation flag
    rw [cell.left.property flag, cell.variation_eq flag]
    exact ((Lipschitz.eval_sub_sq_le (tables.polynomial flag) strip.horizontal point first).trans_eq
      (congrArg (· * (x - interval.lower) ^ 2) (moduli.property flag).symm)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct radius slopeNonnegative)
  have gapPositive : 0 < sample ^ 2 - variation := Arithmetic.sub_pos_direct paid.1
  have samplePositive := (Arithmetic.sq_nonneg_direct (value - sample)).trans_lt
    (difference.trans_lt paid.1)
  have gapBound : sample ^ 2 - variation ≤ 2 * value * sample :=
    (Arithmetic.sub_le_sub_left_direct difference (sample ^ 2)).trans_eq (by
      show sample ^ 2 - (value - sample) ^ 2 = 2 * value * sample - value ^ 2
      ring1) |>.trans ((Arithmetic.sub_le_sub_left_direct (Arithmetic.sq_nonneg_direct value)
        (2 * value * sample)).trans_eq (by ring1))
  have product := Arithmetic.pow_le_pow_direct gapPositive.le gapBound 2
  change (sample ^ 2 - variation) ^ 2 / (4 * sample ^ 2) ≤ value ^ 2
  apply (Field.div_le_iff_pos
    (Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 4) samplePositive)).mpr
  exact product.trans_eq (by ring1)

/-- The same retained sample margins certify the actual original ordinates throughout the cell. -/
private theorem regular_on (cell : Cell tables moduli interval)
    (refines : interval.Refines strip.horizontal) (paid : ∀ flag, cell.Paid flag)
    (x : Rational) (inside : interval.Contains x) :
    strip.lower.Defined (environment ⟨x, 0⟩) ∧ strip.upper.Defined (environment ⟨x, 0⟩) ∧
      strip.lowerAt x < strip.upperAt x := by
  have left := (cell.certificate .lowerDomain refines (paid .lowerDomain)).eval_ne_zero inside
  have right := (cell.certificate .upperDomain refines (paid .upperDomain)).eval_ne_zero inside
  have positive := (cell.certificate .order refines (paid .order)).eval_mul_sample_pos inside
  have sign : 0 < tables.height.eval interval.lower :=
    (paid .order).2 rfl |>.trans_eq (cell.left.property .order)
  have product : 0 < tables.height.eval x * tables.height.eval interval.lower := positive
  exact ⟨fun zero => left ((tables.lowerDen_eval x).trans zero),
    fun zero => right ((tables.upperDen_eval x).trans zero),
    (tables.height_pos_iff x left right).mp (Arithmetic.pos_of_mul_pos_right_direct
      (product.trans_eq (Rat.Fraction.Field.mul_comm _ _)) sign.le)⟩

end Cell

set_option genInjectivity false in
/-- The actual original dyadic traversal at one finite proposed depth.

Every row owns its original domain, endpoint readings and numerical
allowances. The same restricted coefficient tables and root bounds are
shared by every row.
-/
public structure Attempt (strip : GraphStrip) (depth : Nat) where
  /-- The retained finite depth of this exact original attempt. -/
  depthUsed : Nat
  /-- The retained depth is the supplied budget. -/
  depth_eq : depthUsed = depth
  /-- The original ordinate and order tables. -/
  tables : Tables strip
  /-- The exact original coefficient-computed bounds shared by every cell. -/
  moduli : Slopes tables
  /-- The actual depth's ordered cell word. -/
  intervals : List Bounds
  /-- The retained cells are the actual original dyadic parts. -/
  intervals_eq : intervals = parts depth strip.horizontal
  /-- The finite cache of every original attempted cell check. -/
  rows : Vector.DependentVector (fun index : Fin intervals.length =>
    Cell tables moduli (intervals[index.val]'index.isLt))

namespace Attempt

variable {strip : GraphStrip} {depth : Nat}

/-- Retain every depth cell from the same supplied original coefficient caches. -/
private def inspectTables (tables : Tables strip) (moduli : Slopes tables) (depth : Nat) : Attempt strip depth :=
  let intervals := parts depth strip.horizontal
  ⟨depth, rfl, tables, moduli, intervals, rfl, Vector.DependentVector.ofFn fun index =>
    Cell.ofInterval tables moduli (intervals[index.val]'index.isLt)⟩

/-- Retain every exact original cell and its full proposed bounded check. -/
public def inspect (strip : GraphStrip) (depth : Nat) : Attempt strip depth :=
  let tables := Tables.ofStrip strip
  inspectTables tables (slopes tables) depth

/-- The selected cell retains the same original interval, including both original ends. -/
@[expose] public def interval (attempt : Attempt strip depth) (index : Fin attempt.intervals.length) : Bounds :=
  attempt.intervals[index.val]'index.isLt

/-- The actual attempted cell contains only points of the originally declared horizontal interval. -/
theorem contains (attempt : Attempt strip depth) (index : Fin attempt.intervals.length)
    {x : Rational} (inside : (attempt.interval index).Contains x) : strip.horizontal.Contains x :=
  parts_subset depth strip.horizontal
    (attempt.intervals_eq ▸ List.getElem_mem index.isLt) inside

/-- Check the two actual retained endpoints for a violation of original domain or order. -/
public def violation? (attempt : Attempt strip depth) (index : Fin attempt.intervals.length) :
    Option (Violation strip) :=
  let interval := attempt.interval index
  let row := attempt.rows.get index
  match violationAt row.left (attempt.contains index ⟨le_rfl, interval.valid⟩) with
  | some failed => some failed
  | none => violationAt row.right (attempt.contains index ⟨interval.valid, le_rfl⟩)

/-- The exact list of unpaid obligations for each original retained cell in original order. -/
public def unresolved (attempt : Attempt strip depth) : List (Fin attempt.intervals.length × Obligation) :=
  (List.ofFn fun index : Fin attempt.intervals.length => index).flatMap fun index =>
    (Obligation.all.filter fun flag => decide (¬ (attempt.rows.get index).Paid flag)).map fun flag => (index, flag)

/-- A failure appears precisely when its actual same-cell obligation does not pay its tested margin or sign. -/
public theorem mem_unresolved (attempt : Attempt strip depth) (index : Fin attempt.intervals.length)
    (flag : Obligation) :
    (index, flag) ∈ attempt.unresolved ↔ ¬ (attempt.rows.get index).Paid flag := by
  constructor
  · intro appears
    obtain ⟨cell, _, member⟩ := Flatten.mem_flatMap.mp appears
    obtain ⟨obligation, selected, equal⟩ := Map.mem_map.mp member
    cases equal
    exact of_decide_eq_true (Filter.mem_filter.mp selected).2
  · intro unpaid
    apply Flatten.mem_flatMap.mpr
    refine ⟨index, OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩, ?_⟩
    apply Map.mem_map_of_mem
    exact Filter.mem_filter.mpr ⟨flag.mem_all, decide_eq_true unpaid⟩

/-- Passing every finite cell establishes regularity of the original same strip. -/
public theorem regular (attempt : Attempt strip depth)
    (paid : ∀ index flag, (attempt.rows.get index).Paid flag) :
    strip.Regular := by
  have all (x : Rational) (inside : strip.horizontal.Contains x) :
      strip.lower.Defined (environment ⟨x, 0⟩) ∧ strip.upper.Defined (environment ⟨x, 0⟩) ∧
        strip.lowerAt x < strip.upperAt x := by
    obtain ⟨cell, member, located⟩ := parts_cover depth strip.horizontal inside
    have retained : cell ∈ attempt.intervals := attempt.intervals_eq.symm ▸ member
    obtain ⟨n, valid, reading⟩ := Membership.getElem_of_mem retained
    let index : Fin attempt.intervals.length := ⟨n, valid⟩
    have refines : (attempt.interval index).Refines strip.horizontal :=
      ⟨(attempt.contains index ⟨le_rfl, (attempt.interval index).valid⟩).1,
        (attempt.contains index ⟨(attempt.interval index).valid, le_rfl⟩).2⟩
    have cellInside : (attempt.interval index).Contains x :=
      Eq.mpr (congrArg (fun span : Bounds => span.Contains x) reading) located
    exact (attempt.rows.get index).regular_on refines (paid index) x cellInside
  exact ⟨fun x inside => (all x inside).1, fun x inside => (all x inside).2.1,
    fun x inside => (all x inside).2.2⟩

/-- Compute the positive floor of the original accepted cell margins over the original axis.

The minimum uses the original exhaustive finite cell enumeration. The
selected positive bound applies to the same original dense polynomial,
with all sample and variation data inherited from the accepted attempt. -/
public def squaredFloor (attempt : Attempt strip depth) (flag : Obligation)
    (paid : ∀ index, (attempt.rows.get index).Paid flag) :
    {floor : Rational // 0 < floor ∧ ∀ x, strip.horizontal.Contains x →
      floor ≤ (attempt.tables.polynomial flag).eval x ^ 2} := by
  let values := List.ofFn fun index : Fin attempt.intervals.length => (attempt.rows.get index).squareFloor flag
  let lower := Rat.List.Minimum.positiveMinimum values
  have positive : 0 < lower := by
    apply Rat.List.Minimum.positiveMinimum_pos
    intro value member
    obtain ⟨index, value_eq⟩ := OfFn.Basic.mem_ofFn.mp member
    cases value_eq
    exact (attempt.rows.get index).squareFloor_pos flag (paid index)
  refine ⟨lower, positive, ?_⟩
  intro x inside
  obtain ⟨cell, member, located⟩ := parts_cover depth strip.horizontal inside
  have retained : cell ∈ attempt.intervals := attempt.intervals_eq.symm ▸ member
  obtain ⟨n, valid, reading⟩ := Membership.getElem_of_mem retained
  let index : Fin attempt.intervals.length := ⟨n, valid⟩
  have refines : (attempt.interval index).Refines strip.horizontal :=
    ⟨(attempt.contains index ⟨le_rfl, (attempt.interval index).valid⟩).1,
      (attempt.contains index ⟨(attempt.interval index).valid, le_rfl⟩).2⟩
  have cellInside : (attempt.interval index).Contains x :=
    Eq.mpr (congrArg (fun span : Bounds => span.Contains x) reading) located
  have floorMember : (attempt.rows.get index).squareFloor flag ∈ values :=
    OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩
  exact (Rat.List.Minimum.positiveMinimum_le_of_mem floorMember).trans
    ((attempt.rows.get index).squareFloor_le flag (paid index) refines cellInside)

end Attempt

set_option genInjectivity false in
/-- A finite inspection ran out of certified margins at the supplied depth.

The report retains every unpaid obligation with its original cell index.
Every retained endpoint test produced no witnessed violation. The original
cells, values, coefficient moduli, allowances and proposed depth remain
in the indexed attempt.
-/
public structure DepthExhausted {strip : GraphStrip} {depth : Nat} (attempt : Attempt strip depth) where
  /-- The complete original ordered list of unpaid obligations. -/
  obligations : List (Fin attempt.intervals.length × Obligation)
  /-- The list is precisely the original failed-test filter. -/
  obligations_eq : obligations = attempt.unresolved
  /-- At least one original occurrence remains unpaid. -/
  nonempty : obligations ≠ []
  /-- Neither endpoint of any retained cell yielded a violation. -/
  endpoints : ∀ index, attempt.violation? index = none

set_option genInjectivity false in
/-- The bounded inspection yields a certified strip, a genuine rational violation, or unresolved finite obligations. -/
public inductive Outcome {strip : GraphStrip} {depth : Nat} (attempt : Attempt strip depth)
  /-- Every actual original cell paid the three independent obligations. -/
  | certified (paid : ∀ index flag, (attempt.rows.get index).Paid flag)
  /-- An actual original retained endpoint disproves an original condition. -/
  | invalid (index : Fin attempt.intervals.length) (witness : Violation strip)
      (original : attempt.violation? index = some witness)
  /-- The attempted depth exhausted its unresolved margins. -/
  | inconclusive (report : DepthExhausted attempt)

/-- Resolve a single original bounded attempt from its retained sample and margin data. -/
private def resolve {strip : GraphStrip} {depth : Nat} (attempt : Attempt strip depth) : Outcome attempt :=
  let indices := List.ofFn fun index : Fin attempt.intervals.length => index
  let invalid := fun index => (attempt.violation? index).isSome
  match selected : indices.find? invalid with
  | some index => by
    have passed := Search.find?_eq_some_accepts_certificate selected
    cases witness : attempt.violation? index with
    | some actual => exact .invalid index actual witness
    | none =>
      change (attempt.violation? index).isSome = true at passed
      rw [witness] at passed
      cases passed
  | none => by
    have endpoints (index : Fin attempt.intervals.length) : attempt.violation? index = none := by
      have failed := Search.find?_eq_none.mp selected index (OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩)
      change (attempt.violation? index).isSome = false at failed
      cases saved : attempt.violation? index with
      | none => rfl
      | some witness =>
        rw [saved] at failed
        cases failed
    let pending := attempt.unresolved
    if empty : pending = [] then
      have paid : ∀ index flag, (attempt.rows.get index).Paid flag := by
        intro index flag
        by_cases localPaid : (attempt.rows.get index).Paid flag
        · exact localPaid
        · have appeared : (index, flag) ∈ pending := (attempt.mem_unresolved index flag).mpr localPaid
          rw [empty] at appeared
          nomatch appeared
      exact .certified paid
    else exact .inconclusive ⟨pending, rfl, empty, endpoints⟩

/-- Check the original graph-strip expressions at the supplied finite depth. -/
public def check (strip : GraphStrip) (depth : Nat) : (attempt : Attempt strip depth) × Outcome attempt :=
  let attempt := Attempt.inspect strip depth
  ⟨attempt, resolve attempt⟩


set_option genInjectivity false in
/-- Explicit original uniform margins from which the bounded checker can compute enough depth.

A shared positive square floor covers the two original denominator
polynomials and the denominator-cleared height polynomial. Once those
floors are known, the positive height sign at the original left endpoint
fixes its sign throughout the same interval.
-/
public structure UniformBounds {strip : GraphStrip} (tables : Tables strip) where
  /-- A common squared floor for every original polynomial obligation. -/
  floor : Rational
  /-- The supplied common floor is genuinely positive. -/
  positive : 0 < floor
  /-- The floor applies to all three original polynomials throughout the actual domain. -/
  bounded : ∀ flag x, strip.horizontal.Contains x → floor ≤ (tables.polynomial flag).eval x ^ 2
  /-- The original cleared height is positive at the actual left endpoint. -/
  initialOrder : 0 < tables.height.eval strip.horizontal.lower

namespace UniformBounds

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)

variable {strip : GraphStrip} {tables : Tables strip}

/-- Convert original denominator-square floors and height separation into the checker’s common floor.

The bounds concern evaluations of the same original rational expressions
at their original horizontal coordinates. Clearing the order comparison
multiplies the actual height by the square of the two original
denominators, so the conversion keeps their distinct proposed scales.
-/
public def ofOriginal (tables : Tables strip) (lowerFloor upperFloor heightFloor : Rational)
    (lowerPositive : 0 < lowerFloor) (upperPositive : 0 < upperFloor) (heightPositive : 0 < heightFloor)
    (lowerBound : ∀ x, strip.horizontal.Contains x →
      lowerFloor ≤ strip.lower.denominator.eval (environment ⟨x, 0⟩) ^ 2)
    (upperBound : ∀ x, strip.horizontal.Contains x →
      upperFloor ≤ strip.upper.denominator.eval (environment ⟨x, 0⟩) ^ 2)
    (heightBound : ∀ x, strip.horizontal.Contains x → heightFloor ≤ strip.upperAt x - strip.lowerAt x) :
    UniformBounds tables := by
  let orderFloor := (heightFloor * (upperFloor * lowerFloor)) ^ 2
  have orderPositive : 0 < orderFloor := Arithmetic.pow_pos_direct
    (Arithmetic.mul_pos_direct heightPositive (Arithmetic.mul_pos_direct upperPositive lowerPositive)) 2
  have lowerLocal (x : Rational) (inside : strip.horizontal.Contains x) : lowerFloor ≤ tables.lowerDen.eval x ^ 2 :=
    (lowerBound x inside).trans_eq (congrArg (fun value : Rational => value ^ 2) (tables.lowerDen_eval x)).symm
  have upperLocal (x : Rational) (inside : strip.horizontal.Contains x) : upperFloor ≤ tables.upperDen.eval x ^ 2 :=
    (upperBound x inside).trans_eq (congrArg (fun value : Rational => value ^ 2) (tables.upperDen_eval x)).symm
  have heightLocal (x : Rational) (inside : strip.horizontal.Contains x) :
      heightFloor * (upperFloor * lowerFloor) ≤ tables.height.eval x := by
    have lowerNonzero : tables.lowerDen.eval x ≠ 0 := by
      intro zero
      have bound := lowerLocal x inside
      rw [zero, show (0 : Rational) ^ 2 = 0 by decide] at bound
      exact lowerPositive.2 bound
    have upperNonzero : tables.upperDen.eval x ≠ 0 := by
      intro zero
      have bound := upperLocal x inside
      rw [zero, show (0 : Rational) ^ 2 = 0 by decide] at bound
      exact upperPositive.2 bound
    have product := Arithmetic.mul_le_mul_of_nonneg_left_direct (lowerLocal x inside) upperPositive.le
    have second := Arithmetic.mul_le_mul_of_nonneg_right_direct (upperLocal x inside)
      (Arithmetic.sq_nonneg_direct (tables.lowerDen.eval x))
    have square : upperFloor * lowerFloor ≤ (tables.upperDen.eval x * tables.lowerDen.eval x) ^ 2 :=
      (product.trans second).trans_eq (by ring1)
    have first := Arithmetic.mul_le_mul_of_nonneg_left_direct square heightPositive.le
    have last := Arithmetic.mul_le_mul_of_nonneg_right_direct (heightBound x inside)
      (Arithmetic.sq_nonneg_direct (tables.upperDen.eval x * tables.lowerDen.eval x))
    exact (first.trans last).trans_eq (tables.height_eval x lowerNonzero upperNonzero).symm
  refine ⟨min lowerFloor (min upperFloor orderFloor),
    Basic.lt_min lowerPositive (Basic.lt_min upperPositive orderPositive),
    ?_, ?_⟩
  · intro flag x inside
    cases flag
    · exact (Basic.min_le_left _ _).trans (lowerLocal x inside)
    · exact ((Basic.min_le_right _ _).trans
        (Basic.min_le_left _ _)).trans (upperLocal x inside)
    · have paid := Arithmetic.pow_le_pow_direct
        (Arithmetic.mul_nonneg_direct heightPositive.le (Arithmetic.mul_nonneg_direct upperPositive.le
          lowerPositive.le)) (heightLocal x inside) 2
      exact ((Basic.min_le_right _ _).trans
        (Basic.min_le_right _ _)).trans paid
  · exact (Arithmetic.mul_pos_direct heightPositive (Arithmetic.mul_pos_direct upperPositive lowerPositive)).trans_le
      (heightLocal strip.horizontal.lower ⟨le_rfl, strip.horizontal.valid⟩)

/-- The original cleared height has its same positive sign at every original domain point. -/
private theorem height_positive (bounds : UniformBounds tables) (x : Rational)
    (inside : strip.horizontal.Contains x) : 0 < tables.height.eval x := by
  have sign := Dense.Rational.Sign.Interval.Uniform.sign_eq_of_squared_lower tables.height strip.horizontal
    bounds.positive (bounds.bounded .order) ⟨le_rfl, strip.horizontal.valid⟩ inside
  have nonnegative : 0 ≤ tables.height.eval x :=
    of_decide_eq_true (sign.symm.trans (decide_eq_true bounds.initialOrder.le))
  have positiveSquare : 0 < tables.height.eval x ^ 2 :=
    bounds.positive.trans_le (bounds.bounded .order x inside)
  have nonzero : tables.height.eval x ≠ 0 := by
    intro zero
    rw [zero, show (0 : Rational) ^ 2 = 0 by decide] at positiveSquare
    exact positiveSquare.2 (Basic.le_refl _)
  exact ⟨nonnegative, fun nonpositive => nonzero (Basic.le_antisymm _ _ nonpositive nonnegative)⟩

/-- The fixed maximum of the three original coefficient moduli pays every obligation's root variation. -/
private def maximumSlope (moduli : Slopes tables) : Rational :=
  max (moduli.val .lowerDomain) (max (moduli.val .upperDomain) (moduli.val .order))

/-- Each original coefficient modulus is below the same retained maximum. -/
private theorem slope_le_maximum (moduli : Slopes tables) (flag : Obligation) :
    moduli.val flag ≤ maximumSlope moduli := by
  cases flag
  · exact Basic.le_max_left _ _
  · exact (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)
  · exact (Basic.le_max_right _ _).trans (Basic.le_max_right _ _)

/-- The original upper budget has nonnegative magnitude before any refinement. -/
private theorem maximum_nonneg (moduli : Slopes tables) : 0 ≤ maximumSlope moduli := by
  have nonnegative := (Lipschitz.denseHornerSqBounds_nonneg tables.lowerDen strip.horizontal).2
  have retained : 0 ≤ moduli.val .lowerDomain :=
    (moduli.property .lowerDomain).symm ▸ nonnegative
  exact retained.trans (slope_le_maximum moduli .lowerDomain)

/-- The actual squared radius of a dyadic part is the original squared width times the same quarter power. -/
private theorem cell_radius (span : Bounds) (depth : Nat) {interval : Bounds}
    (member : interval ∈ parts depth span) :
    sampleRadiusSq interval interval.lower = span.width ^ 2 * (1 / 4 : Rational) ^ depth := by
  rw [Rat.Interval.Radius.sampleRadiusSq_lower_eq_widthSq]
  change interval.width ^ 2 = _
  rw [Rat.Interval.Bisection.parts_width depth span member]
  have power : ((1 / 2 : Rational) ^ depth) ^ 2 = (1 / 4 : Rational) ^ depth := by
    rw [pow_two, ← Purelib.Algebra.Semiring.Normalization.product_pow,
      show (1 / 2 : Rational) * (1 / 2) = 1 / 4 by decide]
  calc
    _ = span.width ^ 2 * (((1 / 2 : Rational) ^ depth) ^ 2) := by ring1
    _ = _ := congrArg (fun value : Rational => span.width ^ 2 * value) power

/-- The one computed geometric schedule pays every original local variation from the same proposed floor. -/
private theorem paid_on (bounds : UniformBounds tables) (moduli : Slopes tables) (depth : Nat)
    (fine : quarterRadius (maximumSlope moduli * strip.horizontal.width ^ 2) depth < bounds.floor)
    {interval : Bounds} (member : interval ∈ parts depth strip.horizontal)
    (cell : Cell tables moduli interval) (flag : Obligation) : cell.Paid flag := by
  have inside : strip.horizontal.Contains interval.lower :=
    parts_subset depth strip.horizontal member ⟨le_rfl, interval.valid⟩
  have radius := cell.radiusSq_eq.trans (cell_radius strip.horizontal depth member)
  have radiusNonnegative : 0 ≤ cell.radiusSq :=
    cell.radiusSq_eq.symm ▸ Rat.Interval.Radius.sampleRadiusSq_nonneg interval
  have payment : maximumSlope moduli * cell.radiusSq =
      quarterRadius (maximumSlope moduli * strip.horizontal.width ^ 2) depth := by
    rewrite [radius, quarterRadius_eq_mul_pow]
    ring1
  have localPayment := Arithmetic.mul_le_mul_of_nonneg_right_direct (slope_le_maximum moduli flag) radiusNonnegative
  have paid := ((cell.variation_eq flag).trans_le localPayment).trans_lt
    (payment.trans_lt (fine.trans_le (bounds.bounded flag interval.lower inside)))
  refine ⟨paid.trans_eq (congrArg (fun value : Rational => value ^ 2) (cell.left.property flag)).symm, ?_⟩
  intro order
  cases order
  exact (bounds.height_positive interval.lower inside).trans_eq (cell.left.property .order).symm

/-- The original carried margins choose a finite actual inspection whose every cell pays the original tests.

The selected depth depends only on the actual root width, the shared
coefficient moduli and the supplied positive square floor. The result
returns the same finite checked rows as bounded inspection and exact
whole-cell evidence for the original strip.
-/
public def prepare (bounds : UniformBounds tables) :
    (depth : Nat) × (attempt : Attempt strip depth) × PLift (∀ index flag, (attempt.rows.get index).Paid flag) :=
  let moduli := slopes tables
  let scale := maximumSlope moduli * strip.horizontal.width ^ 2
  let depth := firstQuarterBelow scale 0 bounds.floor
  have scaleNonnegative : 0 ≤ scale :=
    Arithmetic.mul_nonneg_direct (maximum_nonneg moduli) (Arithmetic.sq_nonneg_direct _)
  have fine := firstQuarterBelow_accurate scale scaleNonnegative 0 bounds.floor bounds.positive
  let actual := Attempt.inspectTables tables moduli depth
  ⟨depth, actual, ⟨fun index flag => by
    have member : actual.interval index ∈ parts depth strip.horizontal :=
      actual.intervals_eq ▸ (List.getElem_mem index.isLt : actual.interval index ∈ actual.intervals)
    exact bounds.paid_on moduli depth fine member (actual.rows.get index) flag⟩⟩

end UniformBounds

end Preparation
end Purelib.Geometry.Surfaces.Atlas.GraphStrip
