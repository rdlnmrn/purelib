module

public import Purelib.Examples.Geometry.SquareRing.Turning
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Green.Preparation
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring
-- Reduce the eight original lattice boxes to prove their exact constant heights.
import Purelib.Examples.Geometry.SquareRing
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period

/-! # Accuracy-driven Green preparation of the original square-ring charts -/

namespace Purelib.Examples.Geometry.SquareRing

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Rational.Request
open Purelib.Data.Rat
open Fraction.Order
open Bounds.Abs
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Atlas (GraphStrip)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Preparation
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The exact ambient rational box shared by the original eight square charts. -/
private def ambient : Box := ⟨0, 3, 0, 3, by decide +kernel, by decide +kernel⟩

/-- The square ring's actual images are enclosed by its original outer square. -/
private theorem enclosed (bank : Fin 8) (point : Point Rational) (inside : (strips bank).Contains point) :
    ambient.Contains ⟨point.x, point.y⟩ := by
  have original := (covers point).mpr ⟨bank, inside⟩
  exact ⟨original.1, original.2.1, original.2.2.1, original.2.2.2.1⟩

/-- Every original lattice square has exactly one unit of height. -/
private theorem unitHeight : ∀ bank : Fin 8, (boxes bank).yUpper - (boxes bank).yLower = 1 := by
  decide +kernel

/-- Prepare the actual constant graph ordinates with their exact unit domain and height floors. -/
private def checkedBank (bank : Fin 8) : (depth : Nat) × Prepared (strips bank) [] depth := by
  let strip := strips bank
  let tables := Tables.ofStrip strip
  have unitDenominator (x : Rational) :
      1 ≤ (Sparse.constant (R := Rational) (arity := 2) 1).eval (environment (⟨x, 0⟩ : Point Rational)) ^ 2 := by
    rw [Sparse.eval_constant]
    decide +kernel
  have lower (x : Rational) (_ : strip.horizontal.Contains x) :
      1 ≤ strip.lower.denominator.eval (environment (⟨x, 0⟩ : Point Rational)) ^ 2 :=
    unitDenominator x
  have upper (x : Rational) (_ : strip.horizontal.Contains x) :
      1 ≤ strip.upper.denominator.eval (environment (⟨x, 0⟩ : Point Rational)) ^ 2 :=
    unitDenominator x
  have height (x : Rational) (_ : strip.horizontal.Contains x) : 1 ≤ strip.upperAt x - strip.lowerAt x := by
    change 1 ≤ (GraphStrip.ofBox (boxes bank)).upperAt x - (GraphStrip.ofBox (boxes bank)).lowerAt x
    rw [GraphStrip.ofBox_upperAt, GraphStrip.ofBox_lowerAt, unitHeight bank]
  let bounds := UniformBounds.ofOriginal tables 1 1 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) lower upper height
  exact prepareOfBounds bounds (proper bank) []

/-- Derive and retain the original square-ring Green bounds for the admitted selected metric. -/
public def greenBounds {metric : Field} (sources : PeriodSources layout metric) : sources.Green :=
  PeriodSources.Green.ofBanks sources checkedBank ambient enclosed

/-- The actual Euclidean period divisor is between four and sixteen. -/
private theorem period_upper (grid : Quadrature) : grid.fullTurnDenominator ≤ 16 := by
  have square := Arithmetic.pow_le_pow_direct
    ((by decide +kernel : (0 : Rational) ≤ 1).trans grid.one_le_read_one) grid.read_one_le_two 2
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct square (by decide +kernel :
    (0 : Rational) ≤ 4)).trans_eq (by decide +kernel)

/-- The original varying square-ring curves pay the raw angular tolerance at both selected stages. -/
private theorem varying_winding_paid (request : Observation.Request) (grid clock : Quadrature)
    (samples : PeriodSamples region Metric.varying grid clock clock.depth)
    (periodLater : Gram.axisCornerClockDepth cornerDeterminants (Square.pairTarget 4 1 request.targetSq / 32) ≤
      grid.depth)
    (clockLater : Gram.axisCornerClockDepth cornerDeterminants (Square.pairTarget 4 1 request.targetSq / 32) ≤
      clock.depth) :
    Fraction.abs (samples.rawAngular + samples.rawCorners -
      (layout.triangulation.eulerCharacteristic : Rational) * samples.divisorCache.value) ≤
      Square.pairTarget 4 1 request.targetSq := by
  let radius := Square.pairTarget 4 1 request.targetSq
  have positive : 0 < radius := Square.pairTarget_pos (by decide +kernel) (by decide +kernel) request.positive
  have smallPositive : 0 < radius / 32 := Field.div_pos_direct positive (by decide +kernel)
  have budget := Gram.axisCornerClockBudget_paid grid clock cornerDeterminants (by decide +kernel)
    (radius / 32) smallPositive periodLater clockLater
  have corner := (varying_corner_total_le samples).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct budget (by decide +kernel : (0 : Rational) ≤ 2))
  have divisorLower : 0 ≤ samples.divisorCache.value :=
    (by decide +kernel : (0 : Rational) ≤ 4).trans (samples.divisorCache.eq.symm ▸ grid.four_le_fullTurnDenominator)
  have divisorUpper : samples.divisorCache.value ≤ 16 := samples.divisorCache.eq.symm ▸ period_upper grid
  have raw := Arithmetic.mul_le_mul_direct corner divisorUpper divisorLower
    (Arithmetic.abs_nonneg_direct samples.corners |>.trans corner)
  have zero : samples.rawAngular = 0 := by
    rw [samples.rawAngular_eq, varying_rawGeodesic_eq_rawConnection samples]
    ring1
  rw [zero, eulerCharacteristic, show ((0 : Int) : Rational) = 0 by decide +kernel]
  have residual : 0 + samples.rawCorners - 0 * samples.divisorCache.value = samples.rawCorners := by ring1
  rw [residual, samples.rawCorners_eq, abs_mul_direct, abs_of_nonnegative divisorLower]
  refine raw.trans_eq ?_
  calc
    _ = (radius / 32) * 32 := by ring1
    _ = radius := Fraction.Field.div_mul_cancel_of_ne radius 32 (by decide +kernel)

/-- A paid observation of the original varying square-ring metric on its retained grids. -/
public abbrev VaryingReading (request : Observation.Request) :=
  PaidPeriodReading region Metric.varying request

/-- Read the original varying metric from the actual eight cells at an arbitrary requested accuracy.

The retained metric has variable nonsquare determinant. The grid choices
pay the actual sewn Green estimate and the two oppositely directed boundary
components separately before comparing their signed total with Euler zero.
-/
@[noinline] public def readVarying (request : Observation.Request) : VaryingReading request :=
  let sources := PeriodSources.ofMetric layout Metric.varying Metric.varyingAdmission
  sources.readWithInitialGrids region request (fun _ =>
    let bounds := greenBounds sources
    let minimum := Gram.axisCornerClockDepth cornerDeterminants (Square.pairTarget 4 1 request.targetSq / 32)
    bounds.readFromWinding region request minimum (fun _ _ => minimum)
      (fun grid clock samples enough _ finer => varying_winding_paid request grid clock samples enough finer))

end Purelib.Examples.Geometry.SquareRing
