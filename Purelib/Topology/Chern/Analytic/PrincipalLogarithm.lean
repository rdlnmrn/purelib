module

public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Exact
public import Purelib.Approximation.Gaussian.Name.Coherent.Law.Basic
public import Purelib.Approximation.Gaussian.Trigonometric.Euler
public import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Reanchor
import Purelib.NumberTheory.Dirichlet.ComplexLog.Positive
import Purelib.Approximation.Gaussian.Exponential.Laws
public import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Exact
public import Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Positive.Coherent
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Gaussian.Constants
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Tactic.Ring

/-! Principal logarithm charts for nonzero Gaussian rationals, with the positive half-turn on the negative real axis. -/

public section
namespace Purelib.Topology.Chern.Analytic.PrincipalLogarithm

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Exponential.Progressive
open Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Trigonometric.Euler
open Purelib.Data.Gaussian
open Basic (Canonical)
open Constants (imaginaryUnit)
open RationalEmbedding (realPoint)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Field (div_mul_cancel_of_ne mul_pow_direct)

/-- The signed coordinate-axis angle closest to the principal argument, with distinct upper and lower half-turns. -/
inductive AxisAngle where
  /-- Positive real axis. -/
  | zero
  /-- Positive imaginary axis. -/
  | quarter
  /-- Negative real axis reached through the upper half-plane. -/
  | half
  /-- Negative imaginary axis. -/
  | negQuarter
  /-- Negative real axis reached through the lower half-plane. -/
  | negHalf
  deriving DecidableEq

/-- Exact unit on the selected coordinate axis. -/
@[expose] def AxisAngle.unit : AxisAngle → Canonical
  | .zero => 1
  | .quarter => imaginaryUnit
  | .half | .negHalf => -1
  | .negQuarter => -imaginaryUnit

/-- Signed imaginary phase on the original polygon pi channel. -/
@[expose] def AxisAngle.phase : AxisAngle → CoherentNamed
  | .zero => CoherentNamed.Coherence.exact 0
  | .quarter => halfPiPolygon.rotate
  | .half => Pi.Polygon.named.rotate
  | .negQuarter => halfPiPolygon.rotate.neg
  | .negHalf => Pi.Polygon.named.rotate.neg

/-- Exponentiating the signed polygon phase recovers the exact coordinate-axis unit. -/
def AxisAngle.exponential (axis : AxisAngle) : NamedEquivalent (Range.Name.named axis.phase.name)
    (Named.exact axis.unit) := by
  cases axis with
  | zero => exact Range.Exact.automaticExp_zero
  | quarter => exact exp_i_half_pi_polygon
  | half => exact euler_identity_polygon
  | negQuarter => exact exp_neg_i_half_pi_polygon
  | negHalf => exact euler_neg_identity_polygon

/-- Positive radial coordinate and signed transverse slope relative to the selected principal axis.

The displayed product reconstructs the original Gaussian point and the squared slope fits its closed octant. -/
structure Coordinates (z : Canonical) where
  /-- Signed axis angle. -/
  axis : AxisAngle
  /-- Magnitude of the dominant coordinate. -/
  radius : Rational
  /-- The dominant coordinate has nonzero magnitude. -/
  positive : 0 < radius
  /-- Transverse coordinate divided by the oriented dominant coordinate. -/
  slope : Rational
  /-- The transverse slope stays in the closed unit interval about zero. -/
  bounded : slope ^ 2 ≤ 1
  /-- The displayed axis, radius and slope reproduce the original point. -/
  point : (realPoint radius * axis.unit) * (⟨1, slope⟩ : Canonical) = z

constructive_injectivity Coordinates

private theorem leading_ne_zero {a b : Rational} (larger : b ^ 2 ≤ a ^ 2) (apart : a = 0 → b ≠ 0) : a ≠ 0 := by
  intro zero
  have top : b ^ 2 ≤ 0 := larger.trans_eq (zero ▸ (by decide : (0 : Rational) ^ 2 = 0))
  exact apart zero ((Arithmetic.sq_eq_zero_direct b).mp (le_antisymm top (Arithmetic.sq_nonneg_direct b)))

private theorem slope_bound {a b : Rational} (nonzero : a ≠ 0) (larger : b ^ 2 ≤ a ^ 2) : (b / a) ^ 2 ≤ 1 := by
  have pos : 0 < a ^ 2 := (Arithmetic.sq_nonneg_direct a).lt_of_ne
    (fun eq => nonzero ((Arithmetic.sq_eq_zero_direct a).mp eq.symm))
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := a ^ 2) _ pos
  rw [← mul_pow_direct, div_mul_cancel_of_ne _ _ nonzero, _root_.one_mul]
  exact larger

private theorem negative_radius {a : Rational} (negative : a < 0) : 0 < -a :=
  (show (0 : Rational) = -0 by decide).trans_lt (Arithmetic.neg_lt_neg_direct negative)

private theorem horizontal (z : Canonical) (hx : z.re ≠ 0) :
    (⟨z.re, 0⟩ : Canonical) * ⟨1, z.im / z.re⟩ = z := by
  have cancel := div_mul_cancel_of_ne z.im z.re hx
  apply Basic.ext
  · change z.re * 1 - 0 * (z.im / z.re) = z.re
    ring1
  · change z.re * (z.im / z.re) + 0 * 1 = z.im
    exact (show _ = (z.im / z.re) * z.re by ring1).trans cancel

private theorem vertical (z : Canonical) (hy : z.im ≠ 0) :
    (⟨0, z.im⟩ : Canonical) * ⟨1, -(z.re / z.im)⟩ = z := by
  have cancel := div_mul_cancel_of_ne z.re z.im hy
  apply Basic.ext
  · change 0 * 1 - z.im * -(z.re / z.im) = z.re
    exact (show _ = (z.re / z.im) * z.im by ring1).trans cancel
  · change 0 * -(z.re / z.im) + z.im * 1 = z.im
    ring1

private theorem west (x : Rational) : realPoint (-x) * (-1 : Canonical) = ⟨x, 0⟩ := by
  apply Basic.ext
  · change (-x) * (-1) - 0 * (-0) = x
    ring1
  · change (-x) * (-0) + 0 * (-1) = 0
    ring1

/-- Select a principal octant by comparing the two squared rational coordinates.

Ties use the real axis. A negative real point takes the positive half-turn,
while an approach to that ray from below takes the negative half-turn. -/
def coordinates (z : Canonical) (nonzero : z ≠ 0) : Coordinates z := by
  if horizontalAxis : z.im ^ 2 ≤ z.re ^ 2 then
    have hx := leading_ne_zero horizontalAxis (fun x y => nonzero (Basic.ext x y))
    have bound := slope_bound hx horizontalAxis
    have endpoint := horizontal z hx
    if east : 0 < z.re then
      exact ⟨.zero, z.re, east, z.im / z.re, bound, by
        change (realPoint z.re * 1) * _ = z
        rw [Basic.mul_one]; exact endpoint⟩
    else
      have r := negative_radius ((le_of_not_gt east).lt_of_ne hx)
      if z.im < 0 then
        exact ⟨.negHalf, -z.re, r, z.im / z.re, bound, by
          change (realPoint (-z.re) * (-1 : Canonical)) * _ = z
          rw [west]; exact endpoint⟩
      else
        exact ⟨.half, -z.re, r, z.im / z.re, bound, by
          change (realPoint (-z.re) * (-1 : Canonical)) * _ = z
          rw [west]; exact endpoint⟩
  else
    have larger := (lt_of_not_ge horizontalAxis).le
    have hy := leading_ne_zero larger (fun y x => nonzero (Basic.ext x y))
    have bound : (-(z.re / z.im)) ^ 2 ≤ 1 :=
      (show (-(z.re / z.im)) ^ 2 = (z.re / z.im) ^ 2 by ring1).trans_le (slope_bound hy larger)
    have endpoint := vertical z hy
    if north : 0 < z.im then
      refine ⟨.quarter, z.im, north, -(z.re / z.im), bound, ?_⟩
      have center : realPoint z.im * imaginaryUnit = ⟨0, z.im⟩ := by
        apply Basic.ext
        · change z.im * 0 - 0 * 1 = 0
          ring1
        · change z.im * 1 + 0 * 0 = z.im
          ring1
      change (realPoint z.im * imaginaryUnit) * _ = z
      rw [center]; exact endpoint
    else
      refine ⟨.negQuarter, -z.im, negative_radius ((le_of_not_gt north).lt_of_ne hy), -(z.re / z.im), bound, ?_⟩
      have center : realPoint (-z.im) * -imaginaryUnit = ⟨0, z.im⟩ := by
        apply Basic.ext
        · change (-z.im) * (-0) - 0 * (-1) = 0
          ring1
        · change (-z.im) * (-1) + 0 * (-0) = z.im
          ring1
      change (realPoint (-z.im) * -imaginaryUnit) * _ = z
      rw [center]; exact endpoint

/-- Read the signed axis selected by the comparison of the original rational coordinates. -/
theorem coordinates_axis (z : Canonical) (nonzero : z ≠ 0) :
    (coordinates z nonzero).axis =
      if z.im ^ 2 ≤ z.re ^ 2 then
        if 0 < z.re then .zero else if z.im < 0 then .negHalf else .half
      else if 0 < z.im then .quarter else .negQuarter := by
  unfold coordinates
  dsimp only
  repeat' split
  all_goals rfl

/-- The radius is the magnitude of the dominant coordinate, with horizontal ties. -/
theorem coordinates_radius (z : Canonical) (nz : z ≠ 0) :
    (coordinates z nz).radius = if z.im ^ 2 ≤ z.re ^ 2 then
      if 0 < z.re then z.re else -z.re
    else if 0 < z.im then z.im else -z.im := by
  unfold coordinates
  dsimp only
  repeat' split
  all_goals rfl

/-- The signed ratio of transverse to dominant coordinates is independent of the radius. -/
theorem coordinates_slope (z : Canonical) (nz : z ≠ 0) :
    (coordinates z nz).slope = if z.im ^ 2 ≤ z.re ^ 2 then z.im / z.re else -(z.re / z.im) := by
  unfold coordinates
  dsimp only
  repeat' split
  all_goals rfl

/-- Scale the radius of a principal octant by a positive rational, retaining its axis and transverse slope. -/
def Coordinates.scale {z : Canonical} (c : Coordinates z) (k : Rational) (positive : 0 < k) :
    Coordinates (realPoint k * z) where
  axis := c.axis
  radius := k * c.radius
  positive := Arithmetic.mul_pos_direct positive c.positive
  slope := c.slope
  bounded := c.bounded
  point := by
    apply Eq.trans _ (congrArg (realPoint k * ·) c.point)
    rw [show realPoint (k * c.radius) = realPoint k * realPoint c.radius from RationalEmbedding.coordinate_mul _ _]
    ring1

/-- A positive change of radius preserves both coordinates used by the finite principal angle. -/
theorem Coordinates.scale_octant {z : Canonical} (c : Coordinates z) (k : Rational) (positive : 0 < k) :
    (c.scale k positive).axis = c.axis ∧ (c.scale k positive).slope = c.slope := ⟨rfl, rfl⟩

/-- The signed octant selector commutes exactly with positive rational scaling, including on its tie rays. -/
theorem coordinates_scale {z : Canonical} (nz : z ≠ 0) (k : Rational) (positive : 0 < k)
    (productNonzero : realPoint k * z ≠ 0) :
    coordinates (realPoint k * z) productNonzero = (coordinates z nz).scale k positive := by
  have real : (realPoint k * z).re = k * z.re := congrArg Basic.re (Scale.scalar_mul_eq_scale k z)
  have imag : (realPoint k * z).im = k * z.im := congrArg Basic.im (Scale.scalar_mul_eq_scale k z)
  have sq {a b : Rational} (h : a ^ 2 ≤ b ^ 2) : (k * a) ^ 2 ≤ (k * b) ^ 2 := by
    rw [mul_pow_direct, mul_pow_direct]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct h (Arithmetic.sq_nonneg_direct k)
  have strictSq {a b : Rational} (h : a ^ 2 < b ^ 2) : (k * a) ^ 2 < (k * b) ^ 2 := by
    rw [mul_pow_direct, mul_pow_direct]
    exact Arithmetic.mul_lt_mul_of_pos_left_direct (Arithmetic.pow_pos_direct positive 2) h
  have cancel (x y : Rational) := Fraction.Field.mul_div_mul_left_direct k x y positive.ne'
  have neg (x : Rational) : -(k * x) = k * -x := by ring1
  have nonpos {x : Rational} (h : ¬ 0 < x) : ¬ 0 < k * x := by
    have le := Arithmetic.mul_le_mul_of_nonneg_left_direct (le_of_not_gt h) positive.le
    exact not_lt_of_ge (le.trans_eq (Fraction.Field.mul_zero_direct _))
  have nonneg {x : Rational} (h : ¬ x < 0) : ¬ k * x < 0 :=
    not_lt_of_ge (Arithmetic.mul_nonneg_direct positive.le (le_of_not_gt h))
  unfold coordinates
  by_cases hor : z.im ^ 2 ≤ z.re ^ 2
  · have sh : (realPoint k * z).im ^ 2 ≤ (realPoint k * z).re ^ 2 := by rw [imag, real]; exact sq hor
    rw [dite_eq_left sh, dite_eq_left hor]
    by_cases east : 0 < z.re
    · have se : 0 < (realPoint k * z).re := real ▸ Arithmetic.mul_pos_direct positive east
      rw [dite_eq_left se, dite_eq_left east]
      simp only [-eq_self, -iff_self, Coordinates.scale, real, imag, cancel]
      rfl
    · have se : ¬ 0 < (realPoint k * z).re := real ▸ nonpos east
      rw [dite_eq_right se, dite_eq_right east]
      by_cases south : z.im < 0
      · have ss : (realPoint k * z).im < 0 := imag ▸ Arithmetic.mul_neg_of_pos_of_neg_direct positive south
        rw [dite_eq_left ss, dite_eq_left south]
        simp only [-eq_self, -iff_self, Coordinates.scale, real, imag, neg, cancel]
        rfl
      · have ss : ¬ (realPoint k * z).im < 0 := imag ▸ nonneg south
        rw [dite_eq_right ss, dite_eq_right south]
        simp only [-eq_self, -iff_self, Coordinates.scale, real, imag, neg, cancel]
        rfl
  · have sh : ¬ (realPoint k * z).im ^ 2 ≤ (realPoint k * z).re ^ 2 := by
      rw [imag, real]; exact not_le_of_gt (strictSq (lt_of_not_ge hor))
    rw [dite_eq_right sh, dite_eq_right hor]
    by_cases north : 0 < z.im
    · have sn : 0 < (realPoint k * z).im := imag ▸ Arithmetic.mul_pos_direct positive north
      rw [dite_eq_left sn, dite_eq_left north]
      simp only [-eq_self, -iff_self, Coordinates.scale, real, imag, cancel]
      rfl
    · have sn : ¬ 0 < (realPoint k * z).im := imag ▸ nonpos north
      rw [dite_eq_right sn, dite_eq_right north]
      simp only [-eq_self, -iff_self, Coordinates.scale, real, imag, neg, cancel]
      rfl

open Logarithm.Real.Progressive.Positive.Coherent (positiveLog one_ofOutput)
open Logarithm.Real.Progressive.Positive.Coherent renaming exact -> realLog

attribute [local irreducible] Range.Name.named
attribute [local irreducible] positiveLog

private def named_inverse {output input : CoherentNamed}
    (inverse : Name.Coherent.Law.Basic.BitLaw (Range.Coherent.exp output.name) input) :
    NamedEquivalent (Range.Name.named output.name) input.name :=
  inverse.equivalent

private def radial_exp (r : Rational) (positive : 0 < r) :
    NamedEquivalent (Range.Name.named
      (realLog r positive).name) (Named.exact (realPoint r)) :=
  named_inverse (output := realLog r positive)
    (input := CoherentNamed.Coherence.exact (realPoint r))
    (Purelib.NumberTheory.Dirichlet.positiveLog_exp (CoherentNamed.Coherence.exact (realPoint r))
      (Name.PositiveReal.exact r positive))

/-- Every signed axis unit is a nonzero Gaussian rational. -/
theorem AxisAngle.unit_ne_zero (axis : AxisAngle) : axis.unit ≠ 0 := by cases axis <;> decide

/-- Follow the signed axis and the two rational slope steps in the displayed octant. -/
def Coordinates.chart {z : Canonical} (c : Coordinates z) : AnchoredChart (CoherentNamed.Coherence.exact z) := by
  let radial := realLog c.radius c.positive
  have rne : realPoint c.radius ≠ 0 := fun h => c.positive.ne' (congrArg Basic.re h)
  have correction := Exponential.Laws.exp_add_exact radial c.axis.phase (radial_exp c.radius c.positive)
    c.axis.exponential
  exact (AnchoredChart.atSlope (Basic.Canonical.mul_ne_zero rne c.axis.unit_ne_zero) (radial.add c.axis.phase)
      correction c.slope c.bounded).castExact c.point

/-- Construct the principal chart of a nonzero Gaussian rational from its signed axis and exact transverse slope.

The axis correction adds the native positive logarithm of the radius to the
signed polygon phase. Two certified local Cayley steps reach the original point. -/
@[expose] def chart (z : Canonical) (nonzero : z ≠ 0) : AnchoredChart (CoherentNamed.Coherence.exact z) :=
  (coordinates z nonzero).chart

/-- The logarithm of the unit-base slope ray, with exact zero as its initial correction. -/
@[expose] def unitSlope (t : Rational) (bounded : t ^ 2 ≤ 1) : CoherentNamed :=
  (AnchoredChart.atSlope (by decide : (1 : Canonical) ≠ 0) (CoherentNamed.Coherence.exact 0)
    Range.Exact.automaticExp_zero t bounded).output

/-- A principal chart reads its unit-base slope plus the logarithm of its signed axis anchor.

Both transverse Cayley steps have the same normalized input on the two charts. The retained
offset consists of the original positive radial logarithm and the selected polygon phase. -/
def Coordinates.slope_output {z : Canonical} (c : Coordinates z) :
    let offset := (realLog c.radius c.positive).add c.axis.phase
    NamedEquivalent c.chart.output.name ((unitSlope c.slope c.bounded).add offset).name := by
  unfold Coordinates.chart unitSlope
  rw [AnchoredChart.castExact_output]
  apply AnchoredChart.atSlope_translate
  exact (Arithmetic.Add.coherentAdd_zero_left _).symm

/-- On the segment from one minus i to one plus i, the principal chart reads the exact zero-based slope channel.
Both endpoints use the horizontal tie and the original two Cayley steps. -/
def unitSlope_equivalent (t : Rational) (bounded : t ^ 2 ≤ 1) :
    NamedEquivalent (chart ⟨1, t⟩ (fun h => (by decide : (1 : Rational) ≠ 0) (congrArg Basic.re h))).output.name
      (unitSlope t bounded).name := by
  let z : Canonical := ⟨1, t⟩
  have nz : z ≠ 0 := fun h => (by decide : (1 : Rational) ≠ 0) (congrArg Basic.re h)
  let a := coordinates z nz
  have hor : z.im ^ 2 ≤ z.re ^ 2 := bounded.trans_eq (by decide : (1 : Rational) = 1 ^ 2)
  have axis : a.axis = .zero := by
    rw [coordinates_axis, ite_eq_left hor, ite_eq_left (by decide : (0 : Rational) < 1)]
  have radius : a.radius = 1 := by
    rw [coordinates_radius, ite_eq_left hor, ite_eq_left (by decide : (0 : Rational) < 1)]
  have slope : a.slope = t := by
    rw [coordinates_slope, ite_eq_left hor]
    change t / 1 = t
    exact (Fraction.Field.div_eq_mul_inv_direct t 1).trans
      ((congrArg (t * ·) (by decide : (1 : Rational)⁻¹ = 1)).trans (mul_one t))
  let zero := CoherentNamed.Coherence.exact 0
  have atOne {r : Rational} (pos : 0 < r) (eq : r = 1) : NamedEquivalent (realLog r pos).name zero.name := by
    subst r
    exact one_ofOutput pos _ rfl
  have radial := atOne a.positive radius
  have first := Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
    (realLog a.radius a.positive) zero a.axis.phase zero radial
    (show NamedEquivalent a.axis.phase.name zero.name by rw [axis]; exact NamedEquivalent.refl _)
  have same : NamedEquivalent a.chart.output.name (unitSlope a.slope a.bounded).name := by
    have correction := first.trans (Arithmetic.Add.coherentAdd_zero_left zero)
    exact a.slope_output.trans ((Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
      _ _ _ zero (NamedEquivalent.refl _) correction).trans (Arithmetic.Add.coherentAdd_zero_right _))
  have move {s : Rational} (hs : s ^ 2 ≤ 1) (eq : s = t) :
      NamedEquivalent (unitSlope s hs).name (unitSlope t bounded).name := by
    subst s
    exact NamedEquivalent.refl _
  exact same.trans (move a.bounded slope)

/-- At zero transverse slope the chart reads its radial logarithm plus the selected axis phase. -/
def Coordinates.center_output {z : Canonical} (c : Coordinates z) (axis : c.slope = 0) :
    NamedEquivalent c.chart.output.name ((realLog c.radius c.positive).add c.axis.phase).name := by
  cases c
  dsimp only at axis
  subst_vars
  unfold Coordinates.chart
  rw [AnchoredChart.castExact_output, AnchoredChart.atSlope_zero_output]
  exact AnchoredChart.atCorrection_output _ _ _

/-- Select the principal representative of a cardinal unit, assigning the positive half-turn on the cut. -/
@[expose] def AxisAngle.principal : AxisAngle → AxisAngle
  | .negHalf => .half
  | axis => axis

/-- A cardinal Gaussian unit reads its selected polygon phase, with a positive half-turn on the negative real cut. -/
def AxisAngle.unit_output (axis : AxisAngle) (nz : axis.unit ≠ 0) :
    NamedEquivalent (chart axis.unit nz).output.name
      axis.principal.phase.name := by
  let c := coordinates axis.unit nz
  have radius : c.radius = 1 := by
    unfold c
    rw [coordinates_radius]
    cases axis <;> decide
  have center : c.slope = 0 := by
    unfold c
    rw [coordinates_slope]
    cases axis <;> decide
  have selected : c.axis = axis.principal := by
    unfold c
    rw [coordinates_axis]
    cases axis <;> decide
  let radial := realLog c.radius c.positive
  have ident {r : Rational} (pos : 0 < r) (eq : r = 1) :
      NamedEquivalent (realLog r pos).name (Named.exact 0) := by
    subst r
    exact one_ofOutput pos _ rfl
  have remove := Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects radial
    (CoherentNamed.Coherence.exact 0) c.axis.phase c.axis.phase (ident c.positive radius) (NamedEquivalent.refl _)
  have result := (c.center_output center).trans (remove.trans (Arithmetic.Add.coherentAdd_zero_left c.axis.phase))
  rw [selected] at result
  exact result

/-- A common transverse slope transports an additive offset between two axis corrections to their actual outputs. -/
def Coordinates.translate {x y : Canonical} (left : Coordinates x) (right : Coordinates y) (offset : CoherentNamed)
    (same : left.slope = right.slope)
    (correction : NamedEquivalent ((realLog left.radius left.positive).add left.axis.phase).name
      (((realLog right.radius right.positive).add right.axis.phase).add offset).name) :
    NamedEquivalent left.chart.output.name (right.chart.output.add offset).name := by
  cases left
  cases right
  dsimp only at same
  subst_vars
  unfold Coordinates.chart
  rw [AnchoredChart.castExact_output, AnchoredChart.castExact_output]
  exact AnchoredChart.atSlope_translate _ _ _ _ _ _ _ correction _ _

/-- Opposite transverse slopes carry conjugate axis corrections to conjugate outputs of the two original charts. -/
def Coordinates.conjugate {z w : Canonical} (a : Coordinates z) (b : Coordinates w) (slopes : b.slope = -a.slope)
    (corrections : NamedEquivalent ((realLog a.radius a.positive).add a.axis.phase).conj.name
      ((realLog b.radius b.positive).add b.axis.phase).name) :
    NamedEquivalent a.chart.output.conj.name b.chart.output.name := by
  cases a
  cases b
  dsimp only at slopes
  subst_vars
  unfold Coordinates.chart
  rw [AnchoredChart.castExact_output, AnchoredChart.castExact_output]
  exact AnchoredChart.atSlope_conj _ _ _ _ _ _ corrections _ _

/-- A positive rational dilation translates the principal logarithm by the native real logarithm of its factor.

The selected half-turn on the cut is preserved. The original chart and the dilated chart may
choose different radial refinement schedules; their local slope readings agree at every depth. -/
def scale_output (z : Canonical) (nonzero : z ≠ 0) (k : Rational) (positive : 0 < k) :
    Name.Coherent.Law.Basic.BitLaw
      (chart (realPoint k * z) (Canonical.mul_ne_zero (fun h => positive.ne' (congrArg Basic.re h)) nonzero)).output
      ((chart z nonzero).output.add (realLog k positive)) := by
  let c := coordinates z nonzero
  unfold chart
  rw [coordinates_scale nonzero k positive]
  apply Name.Coherent.Law.Basic.BitLaw.ofEquivalent
  refine Coordinates.translate (c.scale k positive) c (realLog k positive) rfl ?_
  let offset := realLog k positive
  let radial := realLog c.radius c.positive
  let phase := c.axis.phase
  have sum := (Purelib.NumberTheory.Dirichlet.positiveLog_exact_mul k c.radius positive c.positive).equivalent
  exact (Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects _ (offset.add radial) phase phase sum
    (NamedEquivalent.refl _)).trans ((Arithmetic.Add.coherentAdd_assoc offset radial phase).trans
      (Arithmetic.Add.coherentAdd_comm offset (radial.add phase)))

/-- On the positive real axis the principal chart agrees with the native positive logarithm. -/
def positive_output (k : Rational) (pos : 0 < k) (nz : realPoint k ≠ 0) :
    NamedEquivalent (chart (realPoint k) nz).output.name (realLog k pos).name := by
  let c : Coordinates (realPoint k) :=
    ⟨.zero, k, pos, 0, by decide, (Basic.mul_one _).trans (Basic.mul_one _)⟩
  have selected : coordinates (realPoint k) nz = c := by
    have hor : (realPoint k).im ^ 2 ≤ (realPoint k).re ^ 2 :=
      (show (0 : Rational) ^ 2 = 0 by decide).trans_le (Arithmetic.sq_nonneg_direct k)
    unfold coordinates
    rw [dite_eq_left hor, dite_eq_left (show 0 < (realPoint k).re from pos)]
    simp only [-eq_self, -iff_self, c, realPoint, show (0 : Rational) / k = 0 from Fraction.Field.zero_mul_direct _]
    rfl
  unfold chart
  rw [selected]
  exact (c.center_output rfl).trans (Arithmetic.Add.coherentAdd_zero_right (realLog k pos))

/-- Multiplication by a positive real factor adds the two principal logarithms on every finite prefix.

This also covers diagonal ties and points on the negative real cut with their selected positive half-turn. -/
def positive_mul (k : Rational) (pos : 0 < k) (z : Canonical) (nz : z ≠ 0) :
    Name.Coherent.Law.Basic.BitLaw
      (chart (realPoint k * z) (Canonical.mul_ne_zero (fun h => pos.ne' (congrArg Basic.re h)) nz)).output
      ((chart (realPoint k) (fun h => pos.ne' (congrArg Basic.re h))).output.add (chart z nz).output) := by
  apply Name.Coherent.Law.Basic.BitLaw.ofEquivalent
  exact (scale_output z nz k pos).equivalent.trans ((Arithmetic.Add.coherentAdd_comm _ _).trans
    (Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects _ _ _ _
      (positive_output k pos _).symm (NamedEquivalent.refl _)))

/-- Exponentiating the principal chart recovers the original Gaussian rational on finite prefixes. -/
def exponential_inverse (z : Canonical) (nonzero : z ≠ 0) :
    NamedEquivalent (Range.Name.named (chart z nonzero).output.name) (Named.exact z) :=
  (chart z nonzero).exponential_inverse

end Purelib.Topology.Chern.Analytic.PrincipalLogarithm
