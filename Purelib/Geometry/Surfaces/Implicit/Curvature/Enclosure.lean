module

public import Purelib.Geometry.Surfaces.Implicit.Curvature
public import Purelib.Geometry.Surfaces.Implicit.Graph.GramEnclosure
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Data.Rat.Interval.Arithmetic.Reciprocal
import Purelib.Data.Rat.Interval.Arithmetic.Square
import Purelib.Data.Rat.Interval.Width
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Finite enclosures of implicit Gaussian curvature and its period density -/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic (constant add add_contains sub sub_contains mul mul_contains reciprocal reciprocal_contains)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- Each actual vector coordinate belongs to its corresponding retained interval. -/
public abbrev ContainsVector (ranges : Vector3 Bounds) (value : Vector3 Rational) : Prop :=
  ranges.t.Contains value.t ∧ ranges.r.Contains value.r ∧ ranges.s.Contains value.s

/-- Each actual matrix entry belongs to its corresponding original entry interval. -/
public abbrev ContainsMatrix (ranges : Matrix3 Bounds) (value : Matrix3 Rational) : Prop :=
  ranges.tt.Contains value.tt ∧ ranges.tr.Contains value.tr ∧ ranges.ts.Contains value.ts ∧
  ranges.rt.Contains value.rt ∧ ranges.rr.Contains value.rr ∧ ranges.rs.Contains value.rs ∧
  ranges.st.Contains value.st ∧ ranges.sr.Contains value.sr ∧ ranges.ss.Contains value.ss

set_option genInjectivity false in
/-- Enclose the original signed curvature and induced Gram determinant using one ambient derivative box.

The gradient and Hessian coefficients are ordered with the graph's
admitted dependent derivative last. The determinant retains its geometric
floor one, so every auxiliary quarter slice admits the same positive norm.
-/
public structure CurvatureEnclosure (gradient : Vector3 Bounds) (hessian : Matrix3 Bounds) where
  /-- The original signed Gaussian curvature interval. -/
  gaussian : Bounds
  /-- The original graph Gram determinant interval. -/
  determinant : Bounds
  /-- The graph metric supplies the uniform determinant floor one. -/
  determinantLower : 1 ≤ determinant.lower
  /-- The two enclosures read the same original gradient and Hessian. -/
  contains : ∀ (first : Vector3 Rational) (second : Matrix3 Rational),
    ContainsVector gradient first → ContainsMatrix hessian second →
      gaussian.Contains (Implicit.gaussian first second) ∧
        determinant.Contains (Graph.gram (Graph.slope first)).determinant

namespace CurvatureEnclosure

/-- Improve a retained lower endpoint with a proved independent floor. -/
private def raiseLower (range : Bounds) (floor : Rational) (belowUpper : floor ≤ range.upper) : Bounds :=
  ⟨max range.lower floor, range.upper, Basic.max_le range.valid belowUpper⟩

/-- Enclosure is preserved at values obeying the independent floor. -/
private theorem raiseLower_contains (range : Bounds) (floor : Rational) (belowUpper : floor ≤ range.upper)
    {value : Rational} (inside : range.Contains value) (above : floor ≤ value) :
    (raiseLower range floor belowUpper).Contains value :=
  ⟨Basic.max_le inside.1 above, inside.2⟩

/-- Enclose the direct signed determinant of two selected coefficient pairs. -/
private def minor (a b c d : Bounds) : Bounds := sub (mul a b) (mul c d)

/-- Each enclosed two-by-two minor carries the exact product signs. -/
private theorem minor_contains {a b c d : Bounds} {x y z w : Rational}
    (ha : a.Contains x) (hb : b.Contains y) (hc : c.Contains z) (hd : d.Contains w) :
    (minor a b c d).Contains (x * y - z * w) :=
  sub_contains (mul_contains a b ha hb) (mul_contains c d hc hd)

/-- Enclose the exact nine signed minors of the original ambient adjugate. -/
private def adjugate (ranges : Matrix3 Bounds) : Matrix3 Bounds :=
  ⟨minor ranges.rr ranges.ss ranges.rs ranges.sr, minor ranges.ts ranges.sr ranges.tr ranges.ss,
    minor ranges.tr ranges.rs ranges.ts ranges.rr, minor ranges.rs ranges.st ranges.rt ranges.ss,
    minor ranges.tt ranges.ss ranges.ts ranges.st, minor ranges.ts ranges.rt ranges.tt ranges.rs,
    minor ranges.rt ranges.sr ranges.rr ranges.st, minor ranges.tr ranges.st ranges.tt ranges.sr,
    minor ranges.tt ranges.rr ranges.tr ranges.rt⟩

/-- The ambient Hessian enclosure contains the exact original adjugate. -/
private theorem adjugate_contains {ranges : Matrix3 Bounds} {value : Matrix3 Rational}
    (inside : ContainsMatrix ranges value) : ContainsMatrix (adjugate ranges) value.adjugate := by
  obtain ⟨tt, tr, ts, rt, rr, rs, st, sr, ss⟩ := inside
  exact ⟨minor_contains rr ss rs sr, minor_contains ts sr tr ss, minor_contains tr rs ts rr,
    minor_contains rs st rt ss, minor_contains tt ss ts st, minor_contains ts rt tt rs,
    minor_contains rt sr rr st, minor_contains tr st tt sr, minor_contains tt rr tr rt⟩

/-- Enclose the original signed three-coordinate dot product. -/
private def dot (left right : Vector3 Bounds) : Bounds :=
  add (add (mul left.t right.t) (mul left.r right.r)) (mul left.s right.s)

/-- The interval dot product contains the original signed dot product. -/
private theorem dot_contains {left right : Vector3 Bounds} {first last : Vector3 Rational}
    (hfirst : ContainsVector left first) (hlast : ContainsVector right last) :
    (dot left right).Contains (first.dot last) :=
  add_contains _ _ (add_contains _ _ (mul_contains _ _ hfirst.1 hlast.1)
    (mul_contains _ _ hfirst.2.1 hlast.2.1)) (mul_contains _ _ hfirst.2.2 hlast.2.2)

/-- The right action of the original matrix on the gradient uses its three signed column pairings. -/
private def rowMul (gradient : Vector3 Bounds) (matrix : Matrix3 Bounds) : Vector3 Bounds :=
  ⟨dot gradient ⟨matrix.tt, matrix.rt, matrix.st⟩, dot gradient ⟨matrix.tr, matrix.rr, matrix.sr⟩,
    dot gradient ⟨matrix.ts, matrix.rs, matrix.ss⟩⟩

/-- Each component of the original row action lies in its computed column pairing interval. -/
private theorem rowMul_contains {gradient : Vector3 Bounds} {matrix : Matrix3 Bounds}
    {first : Vector3 Rational} {second : Matrix3 Rational}
    (hfirst : ContainsVector gradient first) (hsecond : ContainsMatrix matrix second) :
    ContainsVector (rowMul gradient matrix) (second.rowMul first) := by
  obtain ⟨tt, tr, ts, rt, rr, rs, st, sr, ss⟩ := hsecond
  exact ⟨dot_contains (right := ⟨matrix.tt, matrix.rt, matrix.st⟩)
      (last := ⟨second.tt, second.rt, second.st⟩) hfirst ⟨tt, rt, st⟩,
    dot_contains (right := ⟨matrix.tr, matrix.rr, matrix.sr⟩)
      (last := ⟨second.tr, second.rr, second.sr⟩) hfirst ⟨tr, rr, sr⟩,
    dot_contains (right := ⟨matrix.ts, matrix.rs, matrix.ss⟩)
      (last := ⟨second.ts, second.rs, second.ss⟩) hfirst ⟨ts, rs, ss⟩⟩

/-- The original gradient quadrance is the sum of its three squared coordinate readings. -/
private def quadrance (range : Vector3 Bounds) : Bounds :=
  add (add range.t.square range.r.square) range.s.square

/-- The squared coordinate intervals contain the original gradient quadrance. -/
private theorem quadrance_contains {range : Vector3 Bounds} {value : Vector3 Rational}
    (inside : ContainsVector range value) : (quadrance range).Contains value.quadrance := by
  have result := add_contains _ _ (add_contains _ _ (Bounds.square_contains inside.1)
    (Bounds.square_contains inside.2.1)) (Bounds.square_contains inside.2.2)
  refine ⟨result.1.trans_eq ?_, ?_⟩
  · dsimp only [Vector3.quadrance, Vector3.dot]; ring1
  · exact (show value.quadrance = value.t ^ 2 + value.r ^ 2 + value.s ^ 2 by
      dsimp only [Vector3.quadrance, Vector3.dot]; ring1).trans_le result.2

/-- The dependent squared gradient coordinate pays a floor on the ambient quadrance. -/
private theorem pivot_le_quadrance (gradient : Vector3 Rational) : gradient.s ^ 2 ≤ gradient.quadrance := by
  have positive := Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct gradient.t)
    (Arithmetic.sq_nonneg_direct gradient.r)
  calc
    _ = 0 + 0 + gradient.s ^ 2 := by ring1
    _ ≤ (gradient.t ^ 2 + gradient.r ^ 2) + gradient.s ^ 2 :=
      Arithmetic.add_le_add_direct positive le_rfl
    _ = _ := by dsimp only [Vector3.quadrance, Vector3.dot]; ring1

/-- Compute the original signed Gaussian and Gram intervals from a single admitted ambient derivative box.

The cofactor numerator uses the signed Hessian entries. The squared
quadrance denominator has a positive floor from the original pivot. The
same gradient also constructs the original induced Gram enclosure.
-/
public def ofSignedJet (gradient : Vector3 Bounds) (hessian : Matrix3 Bounds) (sign : StrictSign gradient.s) :
    CurvatureEnclosure gradient hessian := by
  let sample : Vector3 Rational := ⟨gradient.t.lower, gradient.r.lower, gradient.s.lower⟩
  have sampleInside : ContainsVector gradient sample :=
    ⟨⟨le_rfl, gradient.t.valid⟩, ⟨le_rfl, gradient.r.valid⟩, ⟨le_rfl, gradient.s.valid⟩⟩
  let numerator := dot (rowMul gradient (adjugate hessian)) gradient
  let length := quadrance gradient
  let pivot := gradient.s.square
  have lengthCeiling : pivot.lower ≤ length.upper :=
    ((Bounds.square_contains sampleInside.2.2).1.trans (pivot_le_quadrance sample)).trans
      (quadrance_contains sampleInside).2
  let lengthSq := (raiseLower length pivot.lower lengthCeiling).square
  have pivotPositive := gradient.s.square_lower_pos (fun inside => sign.ne_zero inside rfl)
  have positive : 0 < lengthSq.lower := (raiseLower length pivot.lower lengthCeiling).square_lower_pos
    (fun inside => ((pivotPositive.trans_le (Basic.le_max_right _ _)).trans_le inside.1).ne' rfl)
  let metric := Graph.GramEnclosure.ofSignedGradient gradient sign
  have areaCeiling : 1 ≤ metric.determinant.upper :=
    (Graph.gram_determinant_floor (Graph.slope sample)).trans
      (metric.contains sample sampleInside.1 sampleInside.2.1 sampleInside.2.2).2.2.2.2
  let area := raiseLower metric.determinant 1 areaCeiling
  refine ⟨mul numerator (reciprocal lengthSq positive), area, Basic.le_max_right _ _, ?_⟩
  intro first second firstInside secondInside
  have lengthFirst : (raiseLower length pivot.lower lengthCeiling).Contains first.quadrance :=
    raiseLower_contains _ _ _ (quadrance_contains firstInside)
      ((Bounds.square_contains firstInside.2.2).1.trans (pivot_le_quadrance first))
  have cofactor := dot_contains (rowMul_contains firstInside (adjugate_contains secondInside)) firstInside
  have numeratorInside : numerator.Contains (Graph.pairing second.adjugate first first) := cofactor
  have gaussianInside := mul_contains numerator _ numeratorInside
    (reciprocal_contains lengthSq positive (Bounds.square_contains lengthFirst))
  refine ⟨?_, raiseLower_contains _ _ _ (metric.contains first firstInside.1 firstInside.2.1 firstInside.2.2).2.2.2
    (Graph.gram_determinant_floor (Graph.slope first))⟩
  rw [gaussian_eq_adjugate, Fraction.Field.div_eq_mul_inv_direct]
  exact gaussianInside

variable {gradient : Vector3 Bounds} {hessian : Matrix3 Bounds}

/-- The original quarter norm is enclosed by the same determinant and auxiliary time intervals. -/
private def normBounds (determinant time : Bounds) : Bounds :=
  let squaredTime := time.square
  let complement := (sub (constant 1) time).square
  add complement (mul determinant squaredTime)

/-- The computed bounds contain the original quarter norm before adding its independent analytic floor. -/
private theorem normBounds_contains {determinant time : Bounds} {value tag : Rational}
    (metric : determinant.Contains value) (inside : time.Contains tag) :
    (normBounds determinant time).Contains (QuarterPeriod.norm value tag) :=
  add_contains _ _ (Bounds.square_contains (sub_contains (left := constant 1) ⟨le_rfl, le_rfl⟩ inside))
    (mul_contains _ _ metric (Bounds.square_contains inside))

/-- Enclose the original signed Gaussian curvature integrand on a full auxiliary interval.

The same graph determinant occurs in both the quarter's weight and its
norm. The norm's independent floor one half permits a rational reciprocal
even when the unfloored interval allows zero.
-/
public def periodRange (saved : CurvatureEnclosure gradient hessian) (time : Bounds) :
    {range : Bounds // ∀ first second tag, ContainsVector gradient first → ContainsMatrix hessian second →
      time.Contains tag → range.Contains (periodDensity first second tag)} := by
  let norm := normBounds saved.determinant time
  have floor (value : Rational) (inside : saved.determinant.Contains value) (tag : Rational) :
      (1 / 2 : Rational) ≤ QuarterPeriod.norm value tag :=
    QuarterPeriod.floor_le_norm (by decide +kernel : (0 : Rational) ≤ 1) le_rfl
      (saved.determinantLower.trans inside.1) tag
  have belowUpper := (floor saved.determinant.lower ⟨le_rfl, saved.determinant.valid⟩ time.lower).trans
    (normBounds_contains ⟨le_rfl, saved.determinant.valid⟩ ⟨le_rfl, time.valid⟩).2
  let positiveNorm := raiseLower norm (1 / 2) belowUpper
  have normPositive : 0 < positiveNorm.lower :=
    (show (0 : Rational) < 1 / 2 by decide +kernel).trans_le (Basic.le_max_right _ _)
  let inverse := reciprocal positiveNorm normPositive
  refine ⟨mul saved.gaussian (mul saved.determinant inverse), ?_⟩
  intro first second tag firstInside secondInside timeInside
  have original := saved.contains first second firstInside secondInside
  have normInside := raiseLower_contains norm _ belowUpper (normBounds_contains original.2 timeInside)
    (floor _ original.2 tag)
  rw [periodDensity_eq]
  exact mul_contains _ _ original.1 (mul_contains _ _ original.2 (reciprocal_contains _ _ normInside))

/-- Enclose deviations of a value from a retained rational center. -/
private def centered (center radius : Rational) (nonnegative : 0 ≤ radius) : Bounds :=
  ⟨center - radius, center + radius, by
    have lower := Arithmetic.sub_le_sub_left_direct nonnegative center
    have upper := Arithmetic.add_le_add_direct (show center ≤ center from le_rfl) nonnegative
    rw [show center - 0 = center by ring1] at lower
    rw [show center + 0 = center by ring1] at upper
    exact lower.trans upper⟩

/-- An absolute deviation bound encloses the original reading between the same two endpoints. -/
private theorem centered_contains {center radius value : Rational} (nonnegative : 0 ≤ radius)
    (bound : Fraction.abs (value - center) ≤ radius) : (centered center radius nonnegative).Contains value := by
  have lower := Arithmetic.sub_le_sub_left_direct
    ((Basic.le_max_right (value - center) (-(value - center))).trans bound) center
  rw [show center - -(value - center) = value by ring1] at lower
  have upper := (Arithmetic.sub_le_iff_le_add_direct).mp
    ((Basic.le_max_left (value - center) (-(value - center))).trans bound)
  exact ⟨lower, upper.trans_eq (show radius + center = center + radius by ring1)⟩

/-- Enclose an actual retained period-weighted reading over the whole original derivative box.

One actual evaluation at the determinant lower endpoint anchors the same
quarter grid. The uniform determinant secant pays all other readings on
that grid, with radius four times the retained determinant width.
-/
public def periodReadRange (saved : CurvatureEnclosure gradient hessian) (grid : QuarterPeriod.Quadrature) :
    {range : Bounds // ∀ first second, ContainsVector gradient first → ContainsMatrix hessian second →
      range.Contains (Implicit.gaussian first second * grid.density (Graph.gram (Graph.slope first)).determinant)} := by
  let determinant := saved.determinant
  let anchor := grid.density determinant.lower
  let allowance := 4 * determinant.width
  have allowanceNonnegative : 0 ≤ allowance :=
    Arithmetic.mul_nonneg_direct (by decide +kernel) determinant.width_nonneg
  let observed := centered anchor allowance allowanceNonnegative
  refine ⟨mul saved.gaussian observed, ?_⟩
  intro first second firstInside secondInside
  have inside := saved.contains first second firstInside secondInside
  let parameter := (Graph.gram (Graph.slope first)).determinant
  have paid := grid.density_secant (lower := 1) (first := parameter) (last := determinant.lower)
    (by decide +kernel) le_rfl (saved.determinantLower.trans inside.2.1) saved.determinantLower
  rw [show (((1 / 2 : Rational)⁻¹) ^ 2) = 4 by decide +kernel,
    Bounds.Abs.abs_of_nonnegative (Arithmetic.sub_nonneg_direct inside.2.1)] at paid
  have radius := paid.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.sub_le_sub_right_direct inside.2.2 determinant.lower) (by decide +kernel))
  exact mul_contains _ _ inside.1 (centered_contains allowanceNonnegative radius)

/-- Enclose the same actual signed reading in the retained grid's full-turn units.

The existing Euclidean normalization is applied to the paid observation
from this same grid. No additional samples of the implicit graph enter it.
-/
public def fullTurnReadRange (saved : CurvatureEnclosure gradient hessian) (grid : QuarterPeriod.Quadrature) :
    {range : Bounds // ∀ first second, ContainsVector gradient first → ContainsMatrix hessian second →
      range.Contains (Implicit.gaussian first second * grid.density (Graph.gram (Graph.slope first)).determinant /
        grid.fullTurnDenominator)} := by
  let native := saved.periodReadRange grid
  let factor := grid.fullTurnDenominator⁻¹
  refine ⟨Interval.Arithmetic.scale factor native.val, ?_⟩
  intro first second firstInside secondInside
  have paid := Interval.Arithmetic.scale_contains factor native.val
    (native.property first second firstInside secondInside)
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  let value := Implicit.gaussian first second * grid.density (Graph.gram (Graph.slope first)).determinant
  exact (show factor * value = value * factor by ring1) ▸ paid

/-- The symmetric magnitude of the original Gaussian interval pays its signed readings. -/
public def gaussianMagnitude (saved : CurvatureEnclosure gradient hessian) : Rational :=
  max saved.gaussian.upper (-saved.gaussian.lower)

/-- The original Gaussian reading's absolute value is bounded by its interval magnitude. -/
public theorem gaussianMagnitude_bound (saved : CurvatureEnclosure gradient hessian)
    {first : Vector3 Rational} {second : Matrix3 Rational}
    (firstInside : ContainsVector gradient first) (secondInside : ContainsMatrix hessian second) :
    Fraction.abs (Implicit.gaussian first second) ≤ saved.gaussianMagnitude := by
  have inside := (saved.contains first second firstInside secondInside).1
  change max (Implicit.gaussian first second) (-Implicit.gaussian first second) ≤
    max saved.gaussian.upper (-saved.gaussian.lower)
  exact Basic.max_le (inside.2.trans (Basic.le_max_left _ _))
    ((Arithmetic.neg_le_neg_direct inside.1).trans (Basic.le_max_right _ _))

/-- Compare two retained quarter grids at the same original admitted implicit graph point.

The uniform rate depends on the original derivative enclosures and both
actual depths. Both readings use the same signed Gaussian coefficient.
-/
public theorem periodRead_sub_le (saved : CurvatureEnclosure gradient hessian) (first last : QuarterPeriod.Quadrature)
    {value : Vector3 Rational} {ambient : Matrix3 Rational}
    (valueInside : ContainsVector gradient value) (ambientInside : ContainsMatrix hessian ambient) :
    let parameter := (Graph.gram (Graph.slope value)).determinant
    let coefficient := Implicit.gaussian value ambient
    Fraction.abs (coefficient * first.density parameter - coefficient * last.density parameter) ≤
      saved.gaussianMagnitude * (QuarterPeriod.Quadrature.densityTimeSlope 1 saved.determinant.upper *
        ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth)) := by
  have inside := (saved.contains value ambient valueInside ambientInside).2
  exact first.weighted_depth_error last (show (0 : Rational) < 1 by decide +kernel) le_rfl
    (saved.determinantLower.trans inside.1) inside.2 (saved.gaussianMagnitude_bound valueInside ambientInside)

end CurvatureEnclosure

end Purelib.Geometry.Surfaces.Implicit
