module

public import Purelib.Geometry.Triangles.Metric.Sector
public import Purelib.Geometry.Plane.Metric.Turning.Period.Corner
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word.Clock
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word.Enclosure
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Observation
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Rat.Sum
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Original proper-sector affine observations in one rational period -/

public section

namespace Purelib.Geometry.Triangles.Metric.Sector

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line (segment_defined)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords (WordInputs)

variable {form : Gram Rational}

/-- Scan the original positively oriented affine connector, retaining both original ray lengths. -/
def affineScan (sector : Sector form) :
    Comparison (Comparison.raySegment (parameter := 1)
      ⟨sector.corner.left.x, sector.corner.left.y⟩ ⟨sector.corner.right.x, sector.corner.right.y⟩) 1 :=
  Comparison.ofSegment (by decide +kernel) ⟨sector.corner.left.x, sector.corner.left.y⟩
    ⟨sector.corner.right.x, sector.corner.right.y⟩ (by
      have oriented := sector.orientation
      unfold positionDeterminant at oriented
      exact (oriented.trans_eq (by ring1)).ne')

/-- The original affine connector in the fixed vertex's retained rational Euclidean coframe. -/
abbrev calibratedAffineSource (sector : Sector form) (grid : Quadrature) :=
  form.calibratedCornerSource grid sector.corner.left sector.corner.right

/-- The calibrated scan consumes the original connector's verified finite clearance. -/
def calibratedAffineScan (sector : Sector form) (grid : Quadrature) (positive : form.Positive) :
    Comparison (sector.calibratedAffineSource grid).edge 1 :=
  form.calibratedCornerScan grid sector.corner.left sector.corner.right positive sector.affineScan

/-- Build one observed word from the original calibrated affine sources, in the same bounded order.

The same canonical period supplies the four original quarter heads. Each
word program is constructed from its own original affine scan and source,
so the geometric sample retains the actual endpoint vectors and clock.
-/
@[noinline] def calibratedAffineWord {count : Nat} (sectors : Fin count → Sector form) (positive : form.Positive)
    (grid : Quadrature) (canonical : Source 1) :
    WordInputs.Preparation (fun index => (sectors index).calibratedAffineSource grid)
      (fun index => (sectors index).calibratedAffineScan grid positive) canonical canonical.observePeriod.2.val := by
  let period := canonical.observePeriod
  exact WordInputs.ofUnitScansEnclosed (fun index => (sectors index).calibratedAffineSource grid)
    (fun index => (sectors index).calibratedAffineScan grid positive)
    (fun _ time _ => segment_defined _ _ time)
    canonical period.1 period.2.property.1 period.2.val period.2.property.2.1 period.2.property.2.2

/-- The normalized finite affine reading of the positive interior sector uses its two original rays. -/
abbrev affineReading (sector : Sector form) (grid clock : Quadrature) : Rational :=
  form.affineCornerReading grid clock sector.corner.left sector.corner.right

/-- The original affine connector's explicit positive Euclidean quadrance floor. -/
def affineFloor (sector : Sector form) :=
  Gram.affineCornerFloor sector.corner.left sector.corner.right sector.orientation.ne'

/-- The uniform calibration rate uses the original sector's explicit Euclidean quadrance floor. -/
abbrev affineRate (sector : Sector form) (domain : Interval.Bounds) : Rational :=
  form.cornerClearanceBudget sector.corner.left sector.corner.right sector.affineFloor.val domain

/-- The exact angular tag scaling uses the two occurrences of the same Euclidean quarter reading. -/
private theorem affineReading_scaled (sector : Sector form) (grid clock : Quadrature) :
    sector.affineReading grid clock * (4 * grid.read 1) =
      Cell.taggedReading clock.cells
        (fun time => grid.density form.determinant *
          form.affineTurningForm sector.corner.left sector.corner.right time) / grid.read 1 := by
  let raw := Cell.taggedReading clock.cells (fun time => grid.density form.determinant *
    form.affineTurningForm sector.corner.left sector.corner.right time)
  let quarter := grid.read 1
  have quarterPositive : 0 < quarter := (by decide +kernel : (0 : Rational) < 1).trans_le grid.one_le_read_one
  have denominatorPositive : 0 < grid.fullTurnDenominator :=
    (by decide +kernel : (0 : Rational) < 4).trans_le grid.four_le_fullTurnDenominator
  change raw / grid.fullTurnDenominator * (4 * quarter) = raw / quarter
  apply Fraction.mul_left_cancel_of_nonzero (factor := quarter) quarterPositive.ne'
  calc
    _ = raw / grid.fullTurnDenominator * grid.fullTurnDenominator := by
      unfold Quadrature.fullTurnDenominator
      change quarter * (raw / (4 * quarter ^ 2) * (4 * quarter)) = raw / (4 * quarter ^ 2) * (4 * quarter ^ 2)
      ring1
    _ = raw := Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne'
    _ = quarter * (raw / quarter) := (Fraction.Field.div_mul_cancel_of_ne _ _ quarterPositive.ne').symm.trans
      (Fraction.Field.mul_comm _ _)

/-- Both actual sector readings use the same tags and weights, with the original rational calibration allowance. -/
theorem affineReading_calibrated_error (sector : Sector form) (positive : form.Positive) (grid clock : Quadrature)
    (domain : Interval.Bounds) (domainPositive : 0 < domain.lower) (unit : domain.Contains 1)
    (covered : domain.Contains form.determinant) :
    Fraction.abs (Cell.taggedReading clock.cells (fun time => ((sector.calibratedAffineSource grid).turningCoefficient
      1 time).re) - sector.affineReading grid clock * (4 * grid.read 1)) ≤
      (1 / 2 : Rational) ^ grid.depth * sector.affineRate domain := by
  rewrite [sector.affineReading_scaled grid clock]
  let floor := sector.affineFloor
  exact form.calibratedCorner_tagged_error_le_of_floor grid clock sector.corner.left sector.corner.right
    positive floor.val floor.property.1 floor.property.2 domain domainPositive unit covered

/-- The original finite sector word pays the total same-clock calibration allowance. -/
theorem affineWord_calibrated_error {count : Nat} (sectors : Fin count → Sector form) (positive : form.Positive)
    (grid clock : Quadrature) (canonical : Source 1)
    (word : WordInputs.Preparation (fun index => (sectors index).calibratedAffineSource grid)
      (fun index => (sectors index).calibratedAffineScan grid positive) canonical canonical.observePeriod.2.val)
    (domain : Interval.Bounds) (domainPositive : 0 < domain.lower) (unit : domain.Contains 1)
    (covered : domain.Contains form.determinant) :
    Fraction.abs (word.taggedReading clock -
      (List.ofFn fun index => (sectors index).affineReading grid clock).sum * (4 * grid.read 1)) ≤
      (List.ofFn fun index => (sectors index).affineRate domain).sum * (1 / 2 : Rational) ^ grid.depth := by
  let step := (1 / 2 : Rational) ^ grid.depth
  let period := 4 * grid.read 1
  let indices := List.ofFn fun index : Fin count => index
  have calibration := Rat.sum_sub_le
    (fun index : Fin count => Cell.taggedReading clock.cells
      (fun time => (((sectors index).calibratedAffineSource grid).turningCoefficient 1 time).re))
    (fun index => (sectors index).affineReading grid clock * period)
    (fun index => (sectors index).affineRate domain * step)
    indices (fun index _ => (sectors index).affineReading_calibrated_error positive grid clock domain
      domainPositive unit covered |>.trans_eq (Fraction.Field.mul_comm _ _))
  rewrite [Rat.Linear.sum_mul_right, Rat.Linear.sum_mul_right] at calibration
  dsimp only [indices] at calibration
  rewrite [OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn] at calibration
  exact calibration

/-- The original finite Gram readings of an ordered word pay its actual canonical framed sample.

The elected model stage and affine clock come from the retained source
word's original errors. The displayed extra term is the separate common
coframe budget at the original period grid, summed over the same sectors.
-/
@[noinline] def affineWord_clockCutoffs {count : Nat} (sectors : Fin count → Sector form) (positive : form.Positive)
    (grid : Quadrature) (canonical : Source 1)
    (word : WordInputs.Preparation (fun index => (sectors index).calibratedAffineSource grid)
      (fun index => (sectors index).calibratedAffineScan grid positive) canonical canonical.observePeriod.2.val)
    (domain : Interval.Bounds) (domainPositive : 0 < domain.lower) (unit : domain.Contains 1)
    (covered : domain.Contains form.determinant) (radius : Rational) (radiusPositive : 0 < radius) :
    {depths : Nat × Nat // ∀ (stage : Nat) (clock : Quadrature),
      depths.1 ≤ stage → depths.2 ≤ clock.depth →
      Fraction.abs (word.wholeSample stage -
        (List.ofFn fun index => (sectors index).affineReading grid clock).sum * (4 * grid.read 1)) ≤
        radius + (List.ofFn fun index => (sectors index).affineRate domain).sum * (1 / 2 : Rational) ^ grid.depth} := by
  let cutoff := word.clockCutoffs radius radiusPositive
  refine ⟨cutoff.val, ?_⟩
  intro stage clock later finer
  let sampled := word.wholeSample stage
  let tagged := word.taggedReading clock
  let original := (List.ofFn fun index => (sectors index).affineReading grid clock).sum * (4 * grid.read 1)
  have clockPaid := cutoff.property stage clock later finer
  have calibration := affineWord_calibrated_error sectors positive grid clock canonical word domain
    domainPositive unit covered
  change Fraction.abs (sampled - original) ≤ _
  rewrite [show sampled - original = (sampled - tagged) + (tagged - original) by ring1]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct clockPaid calibration)

end Purelib.Geometry.Triangles.Metric.Sector
