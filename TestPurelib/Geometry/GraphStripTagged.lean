module

import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Tagged.Period
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring
meta import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Tagged.Period
meta import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # A certified dyadic request on actual native and physical graph-strip tags -/

namespace TestPurelib.Geometry.GraphStripTagged

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Atlas (GraphStrip)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The known strip occupies the middle half of each original ambient vertical fibre. -/
private def middle : Box := ⟨0, 1, 1 / 4, 3 / 4, by decide +kernel, by decide +kernel⟩

/-- The same varying physical density supplies both original mesh readings. -/
private def height (point : Canonical) : Rational := point.im

/-- The original density is bounded by one on the ambient unit box. -/
private theorem magnitude (point : Canonical) (inside : Box.unit.Contains point) :
    Fraction.abs (height point) ≤ 1 := by
  have lower : 0 ≤ point.im := inside.2.2.1
  have upper : point.im ≤ 1 := inside.2.2.2
  change Fraction.abs point.im ≤ 1
  rw [Bounds.Abs.abs_of_nonnegative lower]
  exact upper

/-- The same original density has vertical variation exactly the ordinate difference. -/
private theorem variation (x y z : Rational) (_ : Box.unit.Contains ⟨x, y⟩) (_ : Box.unit.Contains ⟨x, z⟩) :
    Fraction.abs (height ⟨x, y⟩ - height ⟨x, z⟩) ≤ 1 * Fraction.abs (y - z) := by
  rw [Fraction.Field.one_mul]
  exact Fraction.Order.Basic.le_refl _

/-- Keep the original lower tags at the first depth paying both prescribed positive requests. -/
private def selected :=
  let strip := GraphStrip.ofBox middle
  let expressions := RationalMap.Expressions.ofMap strip.forward
  GraphStrip.selectUniformComparison (strip := strip) (GraphStrip.ofBox_regular middle (by decide +kernel))
    expressions Box.unit
    ⟨rfl, rfl⟩ (fun x _ => by
      rw [GraphStrip.ofBox_lowerAt, GraphStrip.ofBox_upperAt]
      decide +kernel)
    (density := height) 1 1 (by decide +kernel) (by decide +kernel) magnitude variation (1 / 2) 4
    (by decide +kernel) (by decide +kernel)

/-- The original closed upper edge keeps its own physical tag in the mask. -/
private def accepted : Bool :=
  let saved := selected
  let physical := saved.physical.mask fun tag => (GraphStrip.ofBox middle).Contains ⟨tag.re, tag.im⟩
  decide (saved.depth = 2 ∧ saved.native.samples.length = 16 ∧ physical.samples.length = 16 ∧
    saved.native.total = 7 / 32 ∧ physical.total = 3 / 8 ∧
    (saved.native.total - physical.total) ^ 2 = 25 / 1024)

#guard accepted

/-- The exact strip used for both closed physical masks. -/
private abbrev strip : GraphStrip := GraphStrip.ofBox middle

/-- The actual Gaussian-tag predicate interpreted by the original strip. -/
private abbrev inside (tag : Canonical) : Prop := strip.Contains ⟨tag.re, tag.im⟩

/-- The enclosing rectangle contains both true ordinates on the original domain. -/
private theorem enclosed (x : Rational) (_ : strip.horizontal.Contains x) :
    Box.unit.yLower ≤ strip.lowerAt x ∧ strip.upperAt x ≤ Box.unit.yUpper := by
  rw [GraphStrip.ofBox_lowerAt, GraphStrip.ofBox_upperAt]
  decide +kernel

/-- The density reads the original height on the strip, with a distinct retained exterior value. -/
private def restrictedHeight (tag : Canonical) : Rational := if inside tag then height tag else 999

/-- The physical determinant gives a positive period parameter on the strip only. -/
private def restrictedDeterminant (tag : Canonical) : Rational := if inside tag then 1 else -1

/-- The exterior determinant does not enter the bound for the true physical readings. -/
private def determinantBounds : Box.AbsoluteBoundsOn inside restrictedDeterminant := by
  refine ⟨⟨1, 0⟩, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro tag member
    rw [restrictedDeterminant, ite_eq_left member]
    decide +kernel
  · intro first last firstInside lastInside
    rw [restrictedDeterminant, restrictedDeterminant, ite_eq_left firstInside, ite_eq_left lastInside,
      show (1 : Rational) - 1 = 0 by decide +kernel, Fraction.Field.zero_mul_direct]
    decide +kernel

/-- The original coefficient has its true bounds only on the admitted physical strip. -/
private def heightBounds : Box.AbsoluteBoundsOn inside restrictedHeight := by
  refine ⟨⟨1, 1⟩, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro tag member
    rw [restrictedHeight, ite_eq_left member]
    exact magnitude tag (GraphStrip.contains_in_rect ⟨rfl, rfl⟩ enclosed tag member)
  · intro first last firstInside lastInside
    rw [restrictedHeight, restrictedHeight, ite_eq_left firstInside, ite_eq_left lastInside, Fraction.Field.one_mul]
    exact Fraction.Order.Basic.le_max_right _ _

/-- The fixed period grid keeps its original chart and physical tags even with unbounded exterior data. -/
private def selectedPeriod :=
  let expressions := RationalMap.Expressions.ofMap strip.forward
  GraphStrip.selectPeriodComparisonOnStrip (GraphStrip.ofBox_regular middle (by decide +kernel))
    expressions Box.unit ⟨rfl, rfl⟩ enclosed (Quadrature.build 0)
    determinantBounds heightBounds 1 (by decide +kernel)
    (fun tag member => (show (1 : Rational) ≤ 1 by decide +kernel).trans_eq (ite_eq_left member).symm)
    (1 / 2) 4 (by decide +kernel) (by decide +kernel)

/-- Check the original outside reading and both actual totals before and after the original point mask. -/
private def regionAccepted : Bool :=
  let saved := selectedPeriod
  let masked := saved.physical.mask inside
  let outside : Option Rational := saved.physical.samples.head?.map (fun sample => sample.value)
  decide (saved.depth = 3 ∧ saved.native.samples.length = 64 ∧ masked.samples.length = 64 ∧
    outside = some (-999 : Rational) ∧ saved.native.total = 15 / 64 ∧ masked.total = 5 / 16 ∧
    (saved.native.total - masked.total) ^ 2 = 25 / 4096)

#guard regionAccepted

/-- The original reciprocal ordinate coefficient is allowed to have a pole at an exterior physical tag. -/
private def reciprocalY : RationalFunction 2 := ⟨Sparse.constant 1, Sparse.atom 1⟩

/-- The actual exterior pole occurs in the requested physical enclosing mesh. -/
example : Box.unit.Contains (⟨0, 0⟩ : Canonical) ∧
    reciprocalY.denominator.eval (environment (⟨0, 0⟩ : Point Rational)) = 0 := by
  refine ⟨by decide +kernel, ?_⟩
  change (Sparse.atom 1).eval (environment (⟨0, 0⟩ : Point Rational)) = 0
  rw [Sparse.eval_atom, Point.environment_one]

/-- The certified denominator floor and resulting quotient bounds apply on the original strip. -/
example : Box.AbsoluteBoundsOn inside
    (fun tag => reciprocalY.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) := by
  apply Box.AbsoluteBoundsOn.ofQuotient reciprocalY Box.unit inside
    (GraphStrip.contains_in_rect ⟨rfl, rfl⟩ enclosed) (1 / 16) (by decide +kernel)
  intro tag member
  have lower : (1 / 4 : Rational) ≤ tag.im := by
    have value := member.2.1
    rw [GraphStrip.ofBox_lowerAt] at value
    exact value
  change (1 / 16 : Rational) ≤ (Sparse.atom 1).eval (environment (⟨tag.re, tag.im⟩ : Point Rational)) ^ 2
  rw [Sparse.eval_atom, Point.environment_one]
  exact (show (1 / 16 : Rational) = (1 / 4 : Rational) ^ 2 by decide +kernel).trans_le
    (Fraction.Order.Arithmetic.pow_le_pow_direct (by decide +kernel) lower 2)

end TestPurelib.Geometry.GraphStripTagged
