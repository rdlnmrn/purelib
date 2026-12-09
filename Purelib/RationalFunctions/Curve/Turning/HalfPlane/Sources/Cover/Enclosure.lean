module

public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
import Purelib.RationalFunctions.Curve.Turning.Expression
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Polynomial.Clearance.Pair.Enclosure
import Purelib.Polynomial.Dense.Rational.Substitution.Affine
import Purelib.Polynomial.Ascending.Rational.Dense
import Purelib.Data.Rat.Geometric.Contraction
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # Rational source budgets from the original strict cover -/

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path (Cover HalfPlane value)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial
open Dense.Rational.Basic (CoordinatePolynomial)
open Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Dense.Rational.Substitution.Affine (subst subst_eval)
open Clearance.Pair.Enclosure (Components)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

set_option genInjectivity false in
/-- Bounds on the original cleared norm and raw numerator throughout one retained interval. -/
private structure TurningRange (edge : PolynomialEdge) (numerator : CoordinatePolynomial)
    (interval : Rat.Interval.Bounds) where
  /-- Certified strict floor on the original path norm. -/
  lower : Rational
  /-- Certified ceiling on that same norm. -/
  upper : Rational
  /-- Certified square ceiling on the original rational numerator. -/
  numeratorCeiling : Rational
  /-- The lower norm bound is genuinely positive. -/
  positive : 0 < lower
  /-- The numerator's square ceiling is nonnegative. -/
  numerator_nonneg : 0 ≤ numeratorCeiling
  /-- All retained bounds hold together at the same original clock. -/
  bounds : ∀ time, interval.Contains time →
    lower ≤ (value edge 1 time).norm ∧ (value edge 1 time).norm ≤ upper ∧
      numerator.eval time ^ 2 ≤ numeratorCeiling

/-- Shift the retained interval to zero and enclose its original norm and numerator there. -/
private def cellRange {edge : PolynomialEdge} (numerator : CoordinatePolynomial) {interval : Rat.Interval.Bounds}
    (cell : HalfPlane edge interval) (span : Rat.Interval.Bounds)
    (contained : ∀ time, span.Contains time → interval.Contains time) : TurningRange edge numerator span := by
  let translate := fun polynomial => subst polynomial span.lower 1
  let shifted : Rat.Interval.Bounds :=
    ⟨0, span.upper - span.lower, Arithmetic.sub_nonneg_direct span.valid⟩
  let cached := Components.prepare (translate edge.realPart) (translate edge.imagPart) shifted
  let raw := translate numerator
  let rawRange := Dense.Rational.Enclosure.Basic.evaluate raw shifted
  let floor := max cached.normFloor cell.pivotCertificate.squaredFloor
  refine ⟨floor, cached.normCeiling, rawRange.squareBound,
    cell.pivotCertificate.squaredFloor_pos.trans_le (Basic.le_max_right _ _), rawRange.squareBound_nonneg, ?_⟩
  intro time inside
  let t := time - span.lower
  have shiftedInside : shifted.Contains t :=
    ⟨Arithmetic.sub_nonneg_direct inside.1, Arithmetic.sub_le_sub_right_direct inside.2 _⟩
  have original : span.lower + 1 * t = time := by dsimp only [t]; ring1
  have real : (translate edge.realPart).eval t = edge.realPart.eval time :=
    (subst_eval _ _ _ _).trans (congrArg edge.realPart.eval original)
  have imaginary : (translate edge.imagPart).eval t = edge.imagPart.eval time :=
    (subst_eval _ _ _ _).trans (congrArg edge.imagPart.eval original)
  have norm : (value edge 1 time).norm = edge.realPart.eval time ^ 2 + edge.imagPart.eval time ^ 2 := by
    change edge.realPart.eval time * edge.realPart.eval time +
      1 * edge.imagPart.eval time * edge.imagPart.eval time = _
    ring1
  have lower := cached.normFloor_le shiftedInside
  have upper := cached.sum_sq_le shiftedInside
  rw [real, imaginary, ← norm] at lower upper
  have rawValue : raw.eval t = numerator.eval time :=
    (subst_eval _ _ _ _).trans (congrArg numerator.eval original)
  have rawInside := Dense.Rational.Enclosure.Basic.evaluate_contains raw shifted shiftedInside
  have rawSquare := rawRange.sq_le_squareBound rawInside
  exact ⟨Basic.max_le lower (cell.norm_one_lower (contained time inside)), upper,
    (congrArg (fun value : Rational => value ^ 2) rawValue).symm.trans_le rawSquare⟩

/-- Join two bounds on the original closed clock at their common cut point. -/
private def joinRanges {edge : PolynomialEdge} {numerator : CoordinatePolynomial}
    {interval : Rat.Interval.Bounds} (cut : Rational)
    (before : interval.lower ≤ cut) (after : cut ≤ interval.upper)
    (first : TurningRange edge numerator ⟨interval.lower, cut, before⟩)
    (last : TurningRange edge numerator ⟨cut, interval.upper, after⟩) :
    TurningRange edge numerator interval := by
  refine ⟨min first.lower last.lower, max first.upper last.upper,
    max first.numeratorCeiling last.numeratorCeiling, Basic.lt_min first.positive last.positive,
    first.numerator_nonneg.trans (Basic.le_max_left _ _), ?_⟩
  intro time inside
  cases Basic.le_total time cut with
  | inl before =>
    have paid := first.bounds time ⟨inside.1, before⟩
    exact ⟨(Basic.min_le_left _ _).trans paid.1, paid.2.1.trans (Basic.le_max_left _ _),
      paid.2.2.trans (Basic.le_max_left _ _)⟩
  | inr after =>
    have paid := last.bounds time ⟨after, inside.2⟩
    exact ⟨(Basic.min_le_right _ _).trans paid.1, paid.2.1.trans (Basic.le_max_right _ _),
      paid.2.2.trans (Basic.le_max_right _ _)⟩

/-- Bisect only the enclosure clock inside one original strict cover cell.

The original pivot supplies the positive norm floor in every child.
The subdivision leaves the original scan, programme clock and chart edges intact.
-/
private def refinedRange {edge : PolynomialEdge} (numerator : CoordinatePolynomial)
    {interval : Rat.Interval.Bounds} (cell : HalfPlane edge interval) :
    (depth : Nat) → (span : Rat.Interval.Bounds) →
    (∀ time, span.Contains time → interval.Contains time) → TurningRange edge numerator span
  | 0, span, contained => cellRange numerator cell span contained
  | depth + 1, span, contained =>
    let cut := Rat.Interval.Bisection.midpoint span
    let before := Rat.Interval.Bisection.lower_le_midpoint span
    let after := Rat.Interval.Bisection.midpoint_le_upper span
    joinRanges cut before after
      (refinedRange numerator cell depth ⟨span.lower, cut, before⟩
        (fun time inside => contained time ⟨inside.1, inside.2.trans after⟩))
      (refinedRange numerator cell depth ⟨cut, span.upper, after⟩
        (fun time inside => contained time ⟨before.trans inside.1, inside.2⟩))

/-- Fold the same original strict cover tree into a quotient range without another scan.

Each split keeps the smaller positive norm floor and the larger of its
children's norm and numerator ceilings. The actual split cut supplies the
applicable original interval certificate at every clock, including the cut.
-/
private def coverRange {edge : PolynomialEdge} (numerator : CoordinatePolynomial)
    {interval : Rat.Interval.Bounds} :
    Cover edge interval → TurningRange edge numerator interval
  | .cell cell => refinedRange numerator cell 2 _ (fun _ inside => inside)
  | .split cut before after left right => joinRanges cut before.le after.le
      (coverRange numerator left) (coverRange numerator right)

set_option genInjectivity false in
/-- A rational-source bank retains its actual computed denominator and numerator budgets. -/
public structure Enclosed {curve : RationalCurve} (prepared : Prepared curve 0 1) {interval : Rat.Interval.Bounds}
    (cover : Cover prepared.edge interval) (raw : RationalPolynomial) where
  /-- The positive denominator lower bound of the enclosure. -/
  lower : Rational
  /-- The denominator upper bound of the enclosure. -/
  upper : Rational
  /-- The numerator squared ceiling of the enclosure. -/
  numerator : Rational
  /-- The retained cover-source bank under those bounds. -/
  sources : CoverSources prepared interval cover cover.leaves
    (fun index => (cover.leaves[index.val]'index.isLt).interval) raw lower upper numerator

/-- Build the same original whole and restricted affine sources with tighter local norm enclosures.

The exact raw turning quotient and its original strict cover are inputs.
Shifted rational Horner enclosures bound each retained cell's norm and
raw numerator before the original split tree combines their ranges.
Every affine source shares the resulting reciprocal and contraction block.
Actual intervals, preparations, programmes and heads are owned by the
existing cover source family.
-/
public def ofEnclosure {curve : RationalCurve} (prepared : Prepared curve 0 1) {interval : Rat.Interval.Bounds}
    (cover : Cover prepared.edge interval) (first : interval.lower = 0) (last : interval.upper = 1)
    (raw : RationalPolynomial) (original : raw = prepared.turningExpression prepared.edge.derivatives 1) :
    Enclosed prepared cover raw := by
  let numerator := Ascending.Rational.Dense.toDense raw.numerator
  let norm := coverRange numerator cover
  let unit : Rat.Interval.Bounds := ⟨0, 1, by decide⟩
  let bound := norm.numeratorCeiling
  let reciprocal := norm.upper⁻¹
  let block := Rat.Geometric.Contraction.block norm.lower norm.upper
  have exactBounds : RefinementProgram.RationalBounds raw norm.lower norm.upper bound := by
    refine ⟨norm.positive, norm.numerator_nonneg, ?_⟩
    intro time lower upper
    have domain : interval.Contains time := ⟨first.trans_le lower, upper.trans_eq last.symm⟩
    have norms := norm.bounds time domain
    have denominator := (congrArg (fun expression =>
      Ascending.Rational.Evaluation.scalarEval time expression.denominator) original).trans
      (prepared.turningExpression_denominator prepared.edge.derivatives 1 time)
    have numeratorAt := Ascending.Rational.Dense.eval raw.numerator time
    exact ⟨norms.1.trans_eq denominator.symm, denominator.trans_le norms.2.1,
      (congrArg (fun value : Rational => value ^ 2) numeratorAt).symm.trans_le norms.2.2⟩
  let leaves := cover.leaves
  let physical := fun index : Fin leaves.length => (leaves[index.val]'index.isLt).interval
  let restricted := Vector.DependentVector.ofFn (fun index =>
    prepared.restrict (physical index).start (physical index).finish)
  let source := fun (span : Partition.Interval) (start : unit.Contains span.start) (stop : unit.Contains span.finish) =>
    let actual := RefinementProgram.AffineSource.ofWholeEndpoints raw span norm.lower norm.upper bound
      exactBounds start stop reciprocal rfl block rfl
    Eq.mp (congrArg (fun power : Rational =>
      RefinementProgram.AffineSource raw span norm.lower norm.upper (power * bound))
      (pow_two (span.finish - span.start)).symm) actual
  let whole := source ⟨0, 1⟩ ⟨le_rfl, unit.valid⟩ ⟨unit.valid, le_rfl⟩
  let pieces := Vector.DependentVector.ofFn fun index : Fin leaves.length =>
    have endpoints := cover.leaves_bounds (leaves[index.val]'index.isLt) (List.getElem_mem index.isLt)
    have lo : 0 ≤ (physical index).start := first.symm.trans_le endpoints.1
    have hi : (physical index).finish ≤ 1 := endpoints.2.trans_eq last
    have ordered := (leaves[index.val]'index.isLt).1.valid
    source (physical index) ⟨lo, ordered.trans hi⟩ ⟨lo.trans ordered, hi⟩
  let heads := Vector.Basic.vectorOfFn (fun index => (pieces.get index).program.output)
  let output := whole.program.output
  exact ⟨norm.lower, norm.upper, bound, ofCaches prepared interval cover leaves physical raw norm.lower norm.upper
    bound restricted rfl (fun _ => rfl) (Vector.DependentVector.ofFn_get _) whole pieces heads
    (Vector.Basic.vectorOfFn_apply _) output rfl⟩

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources
