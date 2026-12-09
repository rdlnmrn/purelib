module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Quadrature
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Frame.Calibration
public import Purelib.Geometry.Rational.Plane.Turn.Differential.Chord.Clock
import Purelib.Geometry.Rational.Plane.Turn.Differential.Chord.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Surfaces.Implicit.Jet

/-! # Angular chord comparisons on original finite joint trim samples -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Sample

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Rational.Plane.Turn.Differential
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3} {patch : Patch equation box normal}
variable {firstClock : Bool} {direction : SolveDirection patch trim firstClock} {request : ReadingRequest patch trim}
variable {solve : Bounds} {start finish : Rational}
variable {atStart : (box.axis (clockAxis normal firstClock)).Contains start}
variable {atFinish : (box.axis (clockAxis normal firstClock)).Contains finish}

/-- Read the calibrated frame jet at the exact original joint crossing's lower sample. -/
public def angularFrame (sample : Sample direction request solve start atStart) : Pair Rational 1 × Pair Rational 1 :=
  (sample.retained.first.differential request.graphJet request.trimJet).calibratedFrameJet request.period

set_option genInjectivity false in
/-- The retained starting frame and ending ray of one original angular chord. -/
public structure ChordEndpoints (first : Sample direction request solve start atStart)
    (last : Sample direction request solve finish atFinish) where
  /-- The exact calibrated starting frame and velocity. -/
  firstFrame : Pair Rational 1 × Pair Rational 1
  /-- The exact calibrated ending frame position. -/
  lastRay : Pair Rational 1
  /-- The starting frame comes from the retained lower observation at the original clock. -/
  first_eq : firstFrame = first.angularFrame
  /-- The ending ray comes from the retained final clock's lower observation. -/
  last_eq : lastRay = last.angularFrame.1

set_option genInjectivity false in
/-- A strictly positive squared-norm floor along one original affine ray chord. -/
public structure ChordFloor (firstRay lastRay : Pair Rational 1) where
  /-- The actual common floor used by the exact chord and nominal jet fee. -/
  value : Rational
  /-- The retained floor is strictly positive. -/
  pos : 0 < value
  /-- The floor bounds the original starting ray's squared norm. -/
  atFirst : value ≤ firstRay.norm
  /-- A quarter of the retained floor bounds the entire original affine chord. -/
  along : ∀ time : Rational, 0 ≤ time → time ≤ 1 → value / 4 ≤ (chordPoint firstRay lastRay time).norm

set_option genInjectivity false in
/-- One original angular chord retains its two calibrated rays and the two independent error terms. -/
public structure AngularChord (first : Sample direction request solve start atStart)
    (last : Sample direction request solve finish atFinish) (chordGrid : Quadrature) where
  /-- The retained calibrated starting frame and ending ray. -/
  endpoints : ChordEndpoints first last
  /-- The original samples were read in increasing physical clock order. -/
  ordered : start ≤ finish
  /-- The strictly positive norm floor shared by the starting ray and affine chord. -/
  floor : ChordFloor endpoints.firstFrame.1 endpoints.lastRay
  /-- The signed tagged affine ray chord reading in full-turn units. -/
  chord : Rational
  /-- The original affine chord is read with the same period as the angular tag. -/
  chord_eq : chord =
    Differential.directed (direction.clockSlice start atStart).boundaryForward
      (chordReading endpoints.firstFrame.1 endpoints.lastRay chordGrid) *
        (request.period.read 1 / request.period.fullTurnDenominator)
  /-- The explicit fee for replacing the weighted original angular reading by the chord. -/
  allowance : Rational
  /-- The fee pays the difference from the exact original sample's stored angular value. -/
  paid : Fraction.abs (chord - (finish - start) * first.terms.angular) ≤ allowance

set_option genInjectivity false in
/-- A chord payment reports the original clock order or the measured unresolved norm floors. -/
public inductive AngularChordOutcome (first : Sample direction request solve start atStart)
    (last : Sample direction request solve finish atFinish) (chordGrid : Quadrature) where
  /-- The submitted finish sample is before the original start. -/
  | reversed (outOfOrder : ¬ start ≤ finish)
  /-- The original chord has neither a paid short displacement nor a positive checked endpoint floor. -/
  | wide (firstFrame : Pair Rational 1 × Pair Rational 1) (lastRay : Pair Rational 1)
      (first_eq : firstFrame = first.angularFrame) (last_eq : lastRay = last.angularFrame.1)
      (unpaid : (¬ (chordIncrement firstFrame.1 lastRay).norm ≤ firstFrame.1.norm / 4) ∧
        (¬ 0 < chordDotFloor firstFrame.1 lastRay) ∧
        (¬ 0 < firstFrame.1.re * lastRay.re) ∧ (¬ 0 < firstFrame.1.im * lastRay.im))
  /-- The weighted original angular reading is paid by the original affine chord and its two fees. -/
  | paid (comparison : AngularChord first last chordGrid)

/-- Pay the same weighted angular term with the already retained frame rays and their exact norm floor. -/
private def angularChordAtFloor (first : Sample direction request solve start atStart)
    (last : Sample direction request solve finish atFinish) (chordGrid : Quadrature)
    (firstFrame : Pair Rational 1 × Pair Rational 1) (first_eq : firstFrame = first.angularFrame)
    (lastRay : Pair Rational 1) (last_eq : lastRay = last.angularFrame.1) (ordered : start ≤ finish)
    (floor : Rational) (positive : 0 < floor) (atFirst : floor ≤ firstFrame.1.norm)
    (along : ∀ time : Rational, 0 ≤ time → time ≤ 1 → floor / 4 ≤ (chordPoint firstFrame.1 lastRay time).norm) :
    AngularChord first last chordGrid :=
  let point := first.retained.first
  let motion := point.differential request.graphJet request.trimJet
  let gradient := PolynomialJet.gradient request.graphRanges normal point.point
  let determinant := Differential.areaDeterminant gradient
  let determinantFloor : 1 ≤ determinant := gram_determinant_floor (slope gradient)
  let domain : Bounds := ⟨1, determinant, determinantFloor⟩
  let width := finish - start
  let forward := (direction.clockSlice start atStart).boundaryForward
  let period := request.period
  let weight := period.read 1 / period.fullTurnDenominator
  let chord := Differential.directed forward (chordReading firstFrame.1 lastRay chordGrid) * weight
  let nominal := Pair.scale width firstFrame.2
  let fee := (chordJetFee firstFrame.1 lastRay nominal floor + chordVariationFee firstFrame.1 lastRay floor) *
    weight + width * motion.angularCalibrationFee period domain
  have paid : Fraction.abs (chord - width * first.terms.angular) ≤ fee := by
    have one : (0 : Rational) < 1 := by decide +kernel
    have original : floor ≤ (motion.calibratedFrameJet period).1.norm :=
      (congrArg (fun frame : Pair Rational 1 × Pair Rational 1 => floor ≤ frame.1.norm) first_eq) ▸ atFirst
    have bounded (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
        floor / 4 ≤ (chordPoint (motion.calibratedFrameJet period).1 lastRay time).norm :=
      (congrArg (fun frame : Pair Rational 1 × Pair Rational 1 =>
        floor / 4 ≤ (chordPoint frame.1 lastRay time).norm) first_eq) ▸ along time low high
    dsimp only [chord, fee, nominal]
    rw [first_eq, first.angular_eq]
    have bound := motion.abs_calibratedChord_sub_le_of_floor
      (point.normalPartial_ne_zero request.graphRanges) period chordGrid
      forward width (Arithmetic.sub_nonneg_direct ordered) lastRay domain one
      ⟨le_rfl, determinantFloor⟩ ⟨determinantFloor, le_rfl⟩ positive original bounded
    rw [motion.calibratedChord_read, motion.calibratedChordFeeAt_read] at bound
    exact bound
  ⟨⟨firstFrame, lastRay, first_eq, last_eq⟩, ordered, ⟨floor, positive, atFirst, along⟩, chord, rfl, fee, paid⟩

/-- A positive affine floor pays both the original endpoint and the quarter-floor chord inequality. -/
private theorem affineFloor_bounds (first last : Pair Rational 1) {floor : Rational} (positive : 0 < floor)
    (bounded : ∀ time : Rational, 0 ≤ time → time ≤ 1 → floor ≤ (chordPoint first last time).norm) :
    (floor ≤ first.norm) ∧
      (∀ time : Rational, 0 ≤ time → time ≤ 1 → floor / 4 ≤ (chordPoint first last time).norm) := by
  have start := bounded 0 le_rfl (by decide +kernel)
  rw [chordPoint_zero] at start
  have quarter : floor / 4 ≤ floor := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide +kernel : (4 : Rational)⁻¹ ≤ 1) positive.le).trans_eq
      (Fraction.Field.mul_one_direct _)
  exact ⟨start, fun time low high => Basic.le_trans _ _ _ quarter (bounded time low high)⟩

/-- Check a chord using the already retained frames of its two original clock samples.

The original short-displacement test has priority and retains its
previous fee. The same affine chord can also be admitted by a positive
dot-product or shared coordinate floor from its actual endpoints.
-/
public def checkAngularChord (first : Sample direction request solve start atStart)
    (last : Sample direction request solve finish atFinish) (chordGrid : Quadrature)
    (firstFrame : Pair Rational 1 × Pair Rational 1) (first_eq : firstFrame = first.angularFrame)
    (lastRay : Pair Rational 1) (last_eq : lastRay = last.angularFrame.1) :
    AngularChordOutcome first last chordGrid :=
  if ordered : start ≤ finish then
    let ray := firstFrame.1
    let pay := angularChordAtFloor first last chordGrid firstFrame first_eq lastRay last_eq ordered
    if near : (chordIncrement ray lastRay).norm ≤ ray.norm / 4 then
      let sample := first.retained.first
      let motion := sample.differential request.graphJet request.trimJet
      let gradient := PolynomialJet.gradient request.graphRanges normal sample.point
      have positive : 0 < ray.norm := by
        change 0 < firstFrame.1.norm
        rw [first_eq]
        exact motion.calibratedFrameRay_norm_pos (sample.normalPartial_ne_zero request.graphRanges)
          request.period ((show (0 : Rational) < 1 by decide +kernel).trans_le
            (gram_determinant_floor (slope gradient)))
      .paid (pay ray.norm positive le_rfl (chordPoint_norm_lower ray lastRay le_rfl near))
    else
      let payAffine (floor : Rational) (positive : 0 < floor)
          (bounded : ∀ time : Rational, 0 ≤ time → time ≤ 1 → floor ≤ (chordPoint ray lastRay time).norm) :=
        let limits := affineFloor_bounds ray lastRay positive bounded
        pay floor positive limits.1 limits.2
      let dotFloor := chordDotFloor ray lastRay
      if dot : 0 < dotFloor then
        .paid (payAffine dotFloor dot (chordDotFloor_le ray lastRay))
      else if horizontal : 0 < ray.re * lastRay.re then
        let floor := chordPivotFloor ray lastRay false
        .paid (payAffine floor (chordPivotFloor_pos ray lastRay false horizontal)
          (chordPivotFloor_le ray lastRay false horizontal))
      else if vertical : 0 < ray.im * lastRay.im then
        let floor := chordPivotFloor ray lastRay true
        .paid (payAffine floor (chordPivotFloor_pos ray lastRay true vertical)
          (chordPivotFloor_le ray lastRay true vertical))
      else .wide firstFrame lastRay first_eq last_eq ⟨near, dot, horizontal, vertical⟩
  else .reversed ordered

/-- Read two original calibrated frames and check their chord using an independent chord grid. -/
public def inspectAngularChord (first : Sample direction request solve start atStart)
    (last : Sample direction request solve finish atFinish) (chordGrid : Quadrature) :
    AngularChordOutcome first last chordGrid :=
  let firstFrame := first.angularFrame
  let lastRay := last.angularFrame.1
  first.checkAngularChord last chordGrid firstFrame rfl lastRay rfl

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Sample
