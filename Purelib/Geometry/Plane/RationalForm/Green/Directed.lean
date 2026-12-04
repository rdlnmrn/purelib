module

public import Purelib.Geometry.Plane.RationalForm.Green.Tagged
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source.Variation
import Purelib.Integration.Partition.Interval.Reading.Reversal
import Purelib.Data.List.Map
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Original directed box clocks for tagged Green estimates -/

namespace Purelib.Geometry.Plane.RationalForm.Green

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.List.Rat.Linear
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box (AbsoluteBounds)
open Purelib.Integration.Partition renaming Interval → AxisCell
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The original normalized parameter domain for a directed rectangular side. -/
@[expose] public def unitClock : Interval.Bounds := ⟨0, 1, by decide +kernel⟩

/-- Sum the actual left tags on all four original directed sides. -/
@[expose] public def directedReading (box : Box) (forms : VectorData (RationalFunction 2) 2)
    (clock : List AxisCell) : Rational :=
  (List.ofFn fun side : Fin 4 =>
    AxisCell.taggedReading clock (fun time => (box.sideCoefficient forms side time).re)).sum

/-- Change a uniform unit reading to the actual affine coordinate intervals. -/
private theorem taggedReading_affine (span : Interval.Bounds) (depth : Nat) (read : Rational → Rational) :
    AxisCell.taggedReading (AxisCell.dyadic unitClock depth)
      (fun time => span.width * read (span.lower + span.width * time)) =
        AxisCell.taggedReading (AxisCell.dyadic span depth) read := by
  let transform (cell : AxisCell) : AxisCell :=
    ⟨span.lower + span.width * cell.start, span.lower + span.width * cell.finish⟩
  have same := AxisCell.dyadic_affine unitClock span depth span.lower span.width (by
    change span.lower + span.width * 0 = span.lower
    ring1) (by
    change span.lower + (span.upper - span.lower) * 1 = span.upper
    ring1)
  change (AxisCell.dyadic unitClock depth).map transform = _ at same
  unfold AxisCell.taggedReading
  rw [← same, Map.map_map]
  apply sum_congr
  intro cell _
  change (cell.finish - cell.start) * (span.width * read (span.lower + span.width * cell.start)) =
    ((span.lower + span.width * cell.finish) - (span.lower + span.width * cell.start)) *
      read (span.lower + span.width * cell.start)
  ring1

/-- A uniform directed clock differs from the forward-coordinate reading only on top and left.

The bottom and right are the exact lower-endpoint folds. Top and left have
negative widths and read upper endpoints of the same forward intervals.
-/
private theorem directedReading_eq (box : Box) (forms : VectorData (RationalFunction 2) 2) (depth : Nat) :
    let x : Interval.Bounds := ⟨box.xLower, box.xUpper, box.x_valid⟩
    let y : Interval.Bounds := ⟨box.yLower, box.yUpper, box.y_valid⟩
    let xs := AxisCell.dyadic x depth
    let ys := AxisCell.dyadic y depth
    let A := coefficientAt forms 0
    let B := coefficientAt forms 1
    directedReading box forms (AxisCell.dyadic unitClock depth) =
      (AxisCell.taggedReading xs (fun s => A ⟨s, box.yLower⟩) +
        AxisCell.taggedReading ys (fun t => B ⟨box.xUpper, t⟩)) -
      ((xs.map fun cell => cell.signedLength * A ⟨cell.finish, box.yUpper⟩).sum +
        (ys.map fun cell => cell.signedLength * B ⟨box.xLower, cell.finish⟩).sum) := by
  let x : Interval.Bounds := ⟨box.xLower, box.xUpper, box.x_valid⟩
  let y : Interval.Bounds := ⟨box.yLower, box.yUpper, box.y_valid⟩
  let clock := AxisCell.dyadic unitClock depth
  let A := coefficientAt forms 0
  let B := coefficientAt forms 1
  have bottom (time : Rational) :
      (box.sideCoefficient forms 0 time).re = x.width * A ⟨x.lower + x.width * time, box.yLower⟩ := by
    rw [Box.sideCoefficient_original]
    change (Box.bottomCoefficient box (forms.get 0) time).re = _
    dsimp only [Box.bottomCoefficient, coefficientAt, x, A, Interval.Bounds.width]
    rw [Fraction.Field.mul_comm time]
    rfl
  have right (time : Rational) :
      (box.sideCoefficient forms 1 time).re = y.width * B ⟨box.xUpper, y.lower + y.width * time⟩ := by
    rw [Box.sideCoefficient_original]
    change (Box.rightCoefficient box (forms.get 1) time).re = _
    dsimp only [Box.rightCoefficient, coefficientAt, y, B, Interval.Bounds.width]
    rw [Fraction.Field.mul_comm time]
    rfl
  have top (time : Rational) :
      (box.sideCoefficient forms 2 time).re =
        (-1 : Rational) * (x.width * A ⟨x.lower + x.upper - (x.lower + x.width * time), box.yUpper⟩) + 0 := by
    have tag : box.xUpper + time * (box.xLower - box.xUpper) =
        x.lower + x.upper - (x.lower + x.width * time) := by
      dsimp only [x, Interval.Bounds.width]
      ring1
    rw [Box.sideCoefficient_original]
    change (Box.topCoefficient box (forms.get 0) time).re = _
    dsimp only [Box.topCoefficient, coefficientAt, A]
    rw [tag]
    let value := A ⟨x.lower + x.upper - (x.lower + x.width * time), box.yUpper⟩
    change (box.xLower - box.xUpper) * value = (-1 : Rational) * (x.width * value) + 0
    dsimp only [x, Interval.Bounds.width]
    ring1
  have left (time : Rational) :
      (box.sideCoefficient forms 3 time).re =
        (-1 : Rational) * (y.width * B ⟨box.xLower, y.lower + y.upper - (y.lower + y.width * time)⟩) + 0 := by
    have tag : box.yUpper + time * (box.yLower - box.yUpper) =
        y.lower + y.upper - (y.lower + y.width * time) := by
      dsimp only [y, Interval.Bounds.width]
      ring1
    rw [Box.sideCoefficient_original]
    change (Box.leftCoefficient box (forms.get 1) time).re = _
    dsimp only [Box.leftCoefficient, coefficientAt, B]
    rw [tag]
    let value := B ⟨box.xLower, y.lower + y.upper - (y.lower + y.width * time)⟩
    change (box.yLower - box.yUpper) * value = (-1 : Rational) * (y.width * value) + 0
    dsimp only [y, Interval.Bounds.width]
    ring1
  have bottomReading := (AxisCell.taggedReading_congr clock
    (first := fun time => (box.sideCoefficient forms 0 time).re) (fun cell _ => bottom cell.start)).trans
    (taggedReading_affine x depth (fun s => A ⟨s, box.yLower⟩))
  have rightReading := (AxisCell.taggedReading_congr clock
    (first := fun time => (box.sideCoefficient forms 1 time).re) (fun cell _ => right cell.start)).trans
    (taggedReading_affine y depth (fun t => B ⟨box.xUpper, t⟩))
  have topReading := AxisCell.taggedReading_congr clock
    (first := fun time => (box.sideCoefficient forms 2 time).re)
    (last := fun time =>
      (-1 : Rational) * (x.width * A ⟨x.lower + x.upper - (x.lower + x.width * time), box.yUpper⟩) + 0)
    (fun cell _ => top cell.start)
  rw [AxisCell.taggedReading_linear,
    taggedReading_affine x depth (fun time => A ⟨x.lower + x.upper - time, box.yUpper⟩),
    AxisCell.taggedReading_reflect x depth (fun time => A ⟨time, box.yUpper⟩)] at topReading
  have leftReading := AxisCell.taggedReading_congr clock
    (first := fun time => (box.sideCoefficient forms 3 time).re)
    (last := fun time =>
      (-1 : Rational) * (y.width * B ⟨box.xLower, y.lower + y.upper - (y.lower + y.width * time)⟩) + 0)
    (fun cell _ => left cell.start)
  rw [AxisCell.taggedReading_linear,
    taggedReading_affine y depth (fun time => B ⟨box.xLower, y.lower + y.upper - time⟩),
    AxisCell.taggedReading_reflect y depth (fun time => B ⟨box.xLower, time⟩)] at leftReading
  have zero : AxisCell.taggedReading clock (fun _ => 0) = 0 := by
    unfold AxisCell.taggedReading
    exact (sum_congr _ _ clock (fun _ _ => Fraction.Field.mul_zero_direct _)).trans (sum_zero clock)
  rw [zero] at topReading leftReading
  dsimp only
  change AxisCell.taggedReading clock (fun t => (box.sideCoefficient forms 0 t).re) +
    (AxisCell.taggedReading clock (fun t => (box.sideCoefficient forms 1 t).re) +
      (AxisCell.taggedReading clock (fun t => (box.sideCoefficient forms 2 t).re) +
        (AxisCell.taggedReading clock (fun t => (box.sideCoefficient forms 3 t).re) + 0))) = _
  rw [bottomReading, rightReading, topReading, leftReading]
  ring1

/-- Sum the two forward-coordinate edge differences using their original lower tags. -/
private theorem productBoundaryReading_eq (box : Box) (xs ys : List AxisCell)
    (A B : Canonical → Rational) :
    Mesh.productBoundaryReading box xs ys A B =
      (AxisCell.taggedReading xs (fun s => A ⟨s, box.yLower⟩) +
        AxisCell.taggedReading ys (fun t => B ⟨box.xUpper, t⟩)) -
      (AxisCell.taggedReading xs (fun s => A ⟨s, box.yUpper⟩) +
        AxisCell.taggedReading ys (fun t => B ⟨box.xLower, t⟩)) := by
  have subtraction (cells : List AxisCell) (first last : Rational → Rational) :
      AxisCell.taggedReading cells (fun s => first s - last s) =
        AxisCell.taggedReading cells first - AxisCell.taggedReading cells last := by
    calc
      _ = AxisCell.taggedReading cells (fun s => (-1 : Rational) * last s + first s) :=
        AxisCell.taggedReading_congr cells (fun cell _ => by ring1)
      _ = _ := by rw [AxisCell.taggedReading_linear]; ring1
  rw [Mesh.productBoundaryReading, subtraction, subtraction]
  ring1

/-- The two original directed-side tag corrections per dyadic step. -/
@[expose] public def directedTagScale (box : Box) (A B : Canonical → Rational)
    (first : AbsoluteBounds box A) (second : AbsoluteBounds box B) : Rational :=
  first.val.slope * (box.xUpper - box.xLower) ^ 2 +
    second.val.slope * (box.yUpper - box.yLower) ^ 2

/-- Pay the top and left tag changes between the forward and original directed rectangular samples.

The slope on each coefficient uses the original rational box. The two
forward samples on the lower and right side agree exactly.
-/
public theorem productBoundary_sub_directed_le (box : Box) (forms : VectorData (RationalFunction 2) 2) (depth : Nat)
    (first : AbsoluteBounds box (coefficientAt forms 0)) (second : AbsoluteBounds box (coefficientAt forms 1)) :
    let xs := AxisCell.dyadic (⟨box.xLower, box.xUpper, box.x_valid⟩ : Interval.Bounds) depth
    let ys := AxisCell.dyadic (⟨box.yLower, box.yUpper, box.y_valid⟩ : Interval.Bounds) depth
    Fraction.abs (Mesh.productBoundaryReading box xs ys (coefficientAt forms 0) (coefficientAt forms 1) -
      directedReading box forms (AxisCell.dyadic unitClock depth)) ≤
      directedTagScale box _ _ first second * (1 / 2 : Rational) ^ depth := by
  let x : Interval.Bounds := ⟨box.xLower, box.xUpper, box.x_valid⟩
  let y : Interval.Bounds := ⟨box.yLower, box.yUpper, box.y_valid⟩
  let xs := AxisCell.dyadic x depth
  let ys := AxisCell.dyadic y depth
  let A := coefficientAt forms 0
  let B := coefficientAt forms 1
  let top (s : Rational) := A ⟨s, box.yUpper⟩
  let left (t : Rational) := B ⟨box.xLower, t⟩
  have topClose (start finish : Rational) (a : x.Contains start) (b : x.Contains finish) :
      Fraction.abs (top start - top finish) ≤ first.val.slope * Fraction.abs (start - finish) := by
    have paid := first.secant ⟨start, box.yUpper⟩ ⟨finish, box.yUpper⟩
      ⟨a.1, a.2, box.y_valid, Basic.le_refl _⟩ ⟨b.1, b.2, box.y_valid, Basic.le_refl _⟩
    change _ ≤ first.val.slope *
      max (Fraction.abs (start - finish)) (Fraction.abs (box.yUpper - box.yUpper)) at paid
    rwa [show box.yUpper - box.yUpper = 0 by ring1, show Fraction.abs (0 : Rational) = 0 by decide +kernel,
      Basic.max_eq_left (Arithmetic.abs_nonneg_direct _)] at paid
  have leftClose (start finish : Rational) (a : y.Contains start) (b : y.Contains finish) :
      Fraction.abs (left start - left finish) ≤ second.val.slope * Fraction.abs (start - finish) := by
    have paid := second.secant ⟨box.xLower, start⟩ ⟨box.xLower, finish⟩
      ⟨Basic.le_refl _, box.x_valid, a.1, a.2⟩ ⟨Basic.le_refl _, box.x_valid, b.1, b.2⟩
    change _ ≤ second.val.slope *
      max (Fraction.abs (box.xLower - box.xLower)) (Fraction.abs (start - finish)) at paid
    rwa [show box.xLower - box.xLower = 0 by ring1, show Fraction.abs (0 : Rational) = 0 by decide +kernel,
      Basic.max_eq_right (Arithmetic.abs_nonneg_direct _)] at paid
  have topPaid := AxisCell.taggedReading_sub_finish_le x depth top first.val.slope topClose
  have leftPaid := AxisCell.taggedReading_sub_finish_le y depth left second.val.slope leftClose
  let topError := AxisCell.taggedReading xs top - (xs.map fun c => c.signedLength * top c.finish).sum
  let leftError := AxisCell.taggedReading ys left - (ys.map fun c => c.signedLength * left c.finish).sum
  dsimp only
  rw [productBoundaryReading_eq, directedReading_eq]
  rw [show _ - _ = -(topError + leftError) from (by
    dsimp only [topError, leftError, top, left, xs, ys, x, y, A, B]
    ring1), abs_neg_direct]
  exact (abs_add_le_direct _ _).trans ((Arithmetic.add_le_add_direct topPaid leftPaid).trans_eq (by
    dsimp only [directedTagScale, x, y, Interval.Bounds.width]
    ring1))

/-- Pay actual directed side samples by exact native curl samples at a common dyadic depth. -/
public theorem uniform_curl_sub_directed_le (box : Box) (forms : VectorData (RationalFunction 2) 2)
    (depth : Nat) (floors : VectorData Rational 2)
    (positive : ∀ index, 0 < floors.get index)
    (lower : ∀ index (tag : Canonical), box.Contains tag →
      floors.get index ≤ (forms.get index).denominator.eval
        (Point.environment (⟨tag.re, tag.im⟩ : Point Rational)) ^ 2)
    (observed : Mesh.Observation (Mesh.uniform box depth) (curlAt forms)) :
    let first := AbsoluteBounds.ofQuotient (forms.get 0) box (floors.get 0) (positive 0) (lower 0)
    let second := AbsoluteBounds.ofQuotient (forms.get 1) box (floors.get 1) (positive 1) (lower 1)
    Fraction.abs (observed.total - directedReading box forms (AxisCell.dyadic unitClock depth)) ≤
      (dyadicCurlScale forms box floors + directedTagScale box _ _ first second) * (1 / 2 : Rational) ^ depth := by
  let x : Interval.Bounds := ⟨box.xLower, box.xUpper, box.x_valid⟩
  let y : Interval.Bounds := ⟨box.yLower, box.yUpper, box.y_valid⟩
  let middle := Mesh.productBoundaryReading box (AxisCell.dyadic x depth) (AxisCell.dyadic y depth)
    (coefficientAt forms 0) (coefficientAt forms 1)
  let last := directedReading box forms (AxisCell.dyadic unitClock depth)
  let first := AbsoluteBounds.ofQuotient (forms.get 0) box (floors.get 0) (positive 0) (lower 0)
  let second := AbsoluteBounds.ofQuotient (forms.get 1) box (floors.get 1) (positive 1) (lower 1)
  have curlPaid := uniform_curl_sub_productBoundary_le forms box depth floors positive
    (fun component point inside => lower component ⟨point.x, point.y⟩ inside) observed
  have directedPaid := productBoundary_sub_directed_le box forms depth first second
  change Fraction.abs (observed.total - last) ≤
    (dyadicCurlScale forms box floors + directedTagScale box (coefficientAt forms 0) (coefficientAt forms 1)
      first second) * (1 / 2 : Rational) ^ depth
  rw [show observed.total - last = (observed.total - middle) + (middle - last) by ring1]
  exact (abs_add_le_direct _ _).trans
    ((Arithmetic.add_le_add_direct curlPaid directedPaid).trans_eq (by ring1))

end Purelib.Geometry.Plane.RationalForm.Green
