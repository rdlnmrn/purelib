module

public import Purelib.Geometry.Triangles.Metric.Sector.Period.Affine.Closure
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Read a closed proper-sector fan to a requested rational accuracy -/

public section

namespace Purelib.Geometry.Triangles.Metric.Sector

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (scale)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords.WordInputs (Preparation)

variable {form : Gram Rational}

/-- The shared period grid must pay the common coframe and actual canonical period error. -/
def affineFanPeriodDepth {count : Nat} (sectors : Fin count → Sector form)
    (canonical : Source 1) (domain : Interval.Bounds) (radius : Rational) : Nat :=
  let rate := (List.ofFn fun index => (sectors index).affineRate domain).sum
  let half := radius / 2
  max (firstQuarterBelow (rate ^ 2) 0 (half ^ 2)) (Preparation.periodGridDepth canonical 1 (half / 2))

/-- Select the original affine clock floor after admitting a supplied shared period grid.

Any shared clock at or beyond the returned floor pays the original
ordered full-turn reading. The retained canonical word uses this exact
period grid and the same local sector rays.
-/
@[noinline] def affineFanClockCutoff {count : Nat} (sectors : Fin (count + 1) → Sector form) (positive : form.Positive)
    (next : Fin (count + 1) → Fin (count + 1))
    (ordering : List.Perm (List.ofFn next) (List.ofFn fun index => index))
    (adjacent : ∀ left right, left.val + 1 = right.val → next left = right)
    (closing : next (Fin.last count) = 0)
    (factors : Fin (count + 1) → Rational) (factorPositive : ∀ index, 0 < factors index)
    (joined : ∀ index, (sectors (next index)).corner.left = scale (factors index) (sectors index).corner.right)
    (cut : Point Rational) (cutNonzero : cut ≠ ⟨0, 0⟩) (selected : Fin (count + 1))
    (selectedInside : (sectors selected).Contains cut)
    (unique : ∀ index, (sectors index).Contains cut → index = selected)
    (canonical : Source 1) (domain : Interval.Bounds) (domainPositive : 0 < domain.lower)
    (unit : domain.Contains 1) (covered : domain.Contains form.determinant)
    (radius : Rational) (radiusPositive : 0 < radius) (grid : Quadrature)
    (finerGrid : affineFanPeriodDepth sectors canonical domain radius ≤ grid.depth) :
    {depth : Nat // ∀ (clock : Quadrature), depth ≤ clock.depth →
      Fraction.abs ((List.ofFn fun index => (sectors index).affineReading grid clock).sum - 1) ≤ radius} := by
  let half := radius / 2
  have halfPositive : 0 < half := Field.div_pos_direct radiusPositive (by decide +kernel)
  let rate := (List.ofFn fun index => (sectors index).affineRate domain).sum
  let rateDepth := firstQuarterBelow (rate ^ 2) 0 (half ^ 2)
  let frameDepth := Preparation.periodGridDepth canonical 1 (half / 2)
  have finerRate : rateDepth ≤ grid.depth :=
    (Data.Nat.Order.le_max_left rateDepth frameDepth).trans finerGrid
  have finerFrame : frameDepth ≤ grid.depth :=
    (Data.Nat.Order.le_max_right rateDepth frameDepth).trans finerGrid
  let word := calibratedAffineWord sectors positive grid canonical
  let meaning := calibratedAffineWord_one sectors positive grid canonical word next ordering adjacent closing factors
    factorPositive joined cut cutNonzero selected selectedInside unique
  let cutoff := word.taggedPeriodClockCutoff 1 meaning half halfPositive
  refine ⟨cutoff.val, ?_⟩
  intro clock finerClock
  let reading := (List.ofFn fun index => (sectors index).affineReading grid clock).sum
  let tags := word.taggedReading clock
  let period := 4 * grid.read 1
  have compared := affineWord_calibrated_error sectors positive grid clock canonical word domain
    domainPositive unit covered
  have squared := Arithmetic.sq_nonneg_direct rate
  have standard : rate * (1 / 2 : Rational) ^ grid.depth ≤ half := by
    have paid := (quarterRadius_antitone squared finerRate).trans
      (firstQuarterBelow_accurate _ squared 0 _ (Arithmetic.exact_rational_sq_pos halfPositive.ne')).le
    apply Arithmetic.le_of_sq_le_sq_direct halfPositive.le
    rewrite [Fraction.Field.mul_pow_direct, Dyadic.half_pow_sq, ← quarterRadius_eq_mul_pow]
    exact paid
  have coframePaid : Fraction.abs (reading * period - tags) ≤ half :=
    (Bounds.Abs.abs_sub_comm_direct _ _).trans_le (compared.trans standard)
  have periodPaid : Fraction.abs (tags - period) ≤ half := by
    have observed := cutoff.property grid clock finerFrame finerClock
    have expected : ((1 : Int) : Rational) * (4 * grid.read 1) = period := by
      change (1 : Rational) * (4 * grid.read 1) = 4 * grid.read 1
      ring1
    rewrite [expected] at observed
    exact observed
  have paid : Fraction.abs (reading * period - period) ≤ radius := by
    rewrite [show reading * period - period = (reading * period - tags) + (tags - period) by ring1]
    refine (Bounds.Abs.abs_add_le_direct _ _).trans ((Arithmetic.add_le_add_direct coframePaid periodPaid).trans_eq ?_)
    calc
      half + half = half * 2 := by ring1
      _ = radius := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)
  have periodLower : (1 : Rational) ≤ period :=
    (by decide +kernel : (1 : Rational) ≤ 4 * 1).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct grid.one_le_read_one (by decide +kernel))
  have periodNonnegative : 0 ≤ period := (by decide +kernel : (0 : Rational) ≤ 1).trans periodLower
  rewrite [show reading * period - period = (reading - 1) * period by ring1,
    Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative periodNonnegative] at paid
  exact ((Fraction.Field.mul_one_direct _).symm.trans_le
    (Arithmetic.mul_le_mul_of_nonneg_left_direct periodLower (Arithmetic.abs_nonneg_direct _))).trans paid

/-- Read the original finite proper sectors of a closed oriented fan within the requested distance of one turn.

The positive cyclic ray meetings and the unique half-open cut establish
the actual canonical period. The supplied positive interval covers the
same fixed local determinant and one. The two selected grids retain all
original rays and ordered signed tags in the normalized result.
-/
@[noinline] def readAffineFan {count : Nat} (sectors : Fin (count + 1) → Sector form) (positive : form.Positive)
    (next : Fin (count + 1) → Fin (count + 1))
    (ordering : List.Perm (List.ofFn next) (List.ofFn fun index => index))
    (adjacent : ∀ left right, left.val + 1 = right.val → next left = right)
    (closing : next (Fin.last count) = 0)
    (factors : Fin (count + 1) → Rational) (factorPositive : ∀ index, 0 < factors index)
    (joined : ∀ index, (sectors (next index)).corner.left = scale (factors index) (sectors index).corner.right)
    (cut : Point Rational) (cutNonzero : cut ≠ ⟨0, 0⟩) (selected : Fin (count + 1))
    (selectedInside : (sectors selected).Contains cut)
    (unique : ∀ index, (sectors index).Contains cut → index = selected)
    (canonical : Source 1) (domain : Interval.Bounds) (domainPositive : 0 < domain.lower)
    (unit : domain.Contains 1) (covered : domain.Contains form.determinant)
    (radius : Rational) (radiusPositive : 0 < radius) :
    (grid : Quadrature) × { clock : Quadrature //
      Fraction.abs ((List.ofFn fun index => (sectors index).affineReading grid clock).sum - 1) ≤ radius } := by
  let grid := Quadrature.build (affineFanPeriodDepth sectors canonical domain radius)
  let cutoff := affineFanClockCutoff sectors positive next ordering adjacent closing factors factorPositive joined
    cut cutNonzero selected selectedInside unique canonical domain domainPositive unit covered radius radiusPositive
    grid (Quadrature.build_depth _).symm.le
  let clock := Quadrature.build cutoff.val
  exact ⟨grid, clock, cutoff.property clock (Quadrature.build_depth _).symm.le⟩

end Purelib.Geometry.Triangles.Metric.Sector
