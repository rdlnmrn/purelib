module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialDensity
public import Purelib.Integration.Partition.Interval.Dyadic.Refinement
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Tactic.Ring

/-! # Refinement of the signed original radial-square readings

Each fine tag has its actual ordered coarse ancestor on both axes.
The exact descendant weights preserve the coarse reading when it is
read on that fine index table. Only the local signed differences remain.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_right sumFin_sub sumFin_cast)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Fin (divNat)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Transversal (WeightedVariation)

/-- A signed reading using the original dyadic interval's exact indexed weights. -/
private def weightedRead (depth : Nat) (read : Fin (2 ^ depth) → Rational) : Rational :=
  sumFin (fun index => (Cell.dyadicCell QuarterPeriod.span depth index).signedLength * read index)

/-- Extending a reading to the actual descendants retains the coarse signed total. -/
private theorem weightedRead_parent (depth extra : Nat) (read : Fin (2 ^ depth) → Rational) :
    weightedRead (depth + extra) (fun fine => read (Cell.dyadicParent depth extra fine)) =
      weightedRead depth read :=
  Cell.sumFin_dyadicParent_reading QuarterPeriod.span depth extra read

/-- A pointwise bound on the same original dyadic tags pays the signed reading difference. -/
private theorem weightedRead_gap (depth : Nat) (first last : Fin (2 ^ depth) → Rational) {error : Rational}
    (paid : ∀ index, Fraction.abs (first index - last index) ≤ error) :
    Fraction.abs (weightedRead depth first - weightedRead depth last) ≤ error := by
  let weight := fun index : Fin (2 ^ depth) => (Cell.dyadicCell QuarterPeriod.span depth index).signedLength
  let gap := fun index => weight index * first index - weight index * last index
  have pointwise (index : Fin (2 ^ depth)) : Fraction.abs (gap index) ≤ weight index * error := by
    have nonnegative : 0 ≤ weight index := by
      change 0 ≤ (Cell.dyadicCell QuarterPeriod.span depth index).signedLength
      rw [Cell.dyadicCell_signedLength]
      exact (Cell.dyadicPart QuarterPeriod.span depth index).width_nonneg
    have split : gap index = weight index * (first index - last index) := by
      unfold gap
      ring1
    rw [split, Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative nonnegative]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct (paid index) nonnegative
  unfold weightedRead
  rw [← sumFin_sub]
  refine (abs_sumFin_le gap).trans ((sumFin_le pointwise).trans_eq ?_)
  rw [sumFin_mul_right]
  change (sumFin fun index => (Cell.dyadicCell QuarterPeriod.span depth index).signedLength) * error = error
  rw [Cell.sumFin_dyadicLength]
  change 1 * error = error
  exact Fraction.Field.one_mul error

/-- The original radial-square product reading retains independent row and column weights. -/
private def squareRead (depth : Nat) (read : Fin (2 ^ depth) → Fin (2 ^ depth) → Rational) : Rational :=
  weightedRead depth (fun row => weightedRead depth (read row))

/-- Prolonging both original coordinates preserves their signed product reading. -/
private theorem squareRead_parent (depth extra : Nat)
    (read : Fin (2 ^ depth) → Fin (2 ^ depth) → Rational) :
    squareRead (depth + extra) (fun row column =>
      read (Cell.dyadicParent depth extra row) (Cell.dyadicParent depth extra column)) = squareRead depth read := by
  unfold squareRead
  calc
    _ = weightedRead (depth + extra) (fun row => weightedRead depth (read (Cell.dyadicParent depth extra row))) := by
      unfold weightedRead
      exact sumFin_congr (fun index => congrArg (fun value => _ * value)
        (weightedRead_parent depth extra (read (Cell.dyadicParent depth extra index))))
    _ = _ := weightedRead_parent depth extra (fun index => weightedRead depth (read index))

/-- A local paid difference at every paired fine tag pays the original two signed spatial sums. -/
private theorem squareRead_gap (depth extra : Nat)
    (first : Fin (2 ^ depth) → Fin (2 ^ depth) → Rational)
    (last : Fin (2 ^ (depth + extra)) → Fin (2 ^ (depth + extra)) → Rational) {error : Rational}
    (paid : ∀ row column, Fraction.abs (first (Cell.dyadicParent depth extra row)
      (Cell.dyadicParent depth extra column) - last row column) ≤ error) :
    Fraction.abs (squareRead depth first - squareRead (depth + extra) last) ≤ error := by
  rw [← squareRead_parent depth extra first]
  unfold squareRead
  exact weightedRead_gap (depth + extra) _ _ (fun row => weightedRead_gap (depth + extra) _ _ (paid row))

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights} {quarter : QuarterPeriod.Quadrature}
  {depth extra firstClock lastClock : Nat}

/-- The original retained spatial count agrees with the original dyadic subdivision count. -/
private theorem spatialCount (reading : CurvatureObservation seed depth firstClock quarter) :
    reading.cells.length = 2 ^ depth :=
  (congrArg List.length reading.cells_eq).trans (Cell.dyadic_count QuarterPeriod.span depth)

/-- Resolve the actual retained index of the corresponding original dyadic index. -/
private def originalIndex (reading : CurvatureObservation seed depth firstClock quarter) (index : Fin (2 ^ depth)) :
    Fin reading.cells.length :=
  Fin.cast reading.spatialCount.symm index

/-- The retained occurrence reads the same original dyadic interval. -/
private theorem originalCell_eq (reading : CurvatureObservation seed depth firstClock quarter)
    (index : Fin (2 ^ depth)) :
    reading.cells.get (reading.originalIndex index) = Cell.dyadicCell QuarterPeriod.span depth index := by
  rw [Cell.dyadicCell_get]
  let target := Fin.cast (Cell.dyadic_count QuarterPeriod.span depth).symm index
  change reading.cells[index.val]'((reading.originalIndex index).isLt) =
    (Cell.dyadic QuarterPeriod.span depth)[index.val]'target.isLt
  exact getElem_congr reading.cells_eq rfl (reading.originalIndex index).isLt

/-- Transport an original sample through identities of its two retained cells. -/
private def transportSample {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
    {jet : PolynomialJet first} {row column targetRow targetColumn : Cell}
    (rows : row = targetRow) (columns : column = targetColumn)
    (sample : Sample seed jet quarter firstClock row column) :
    Sample seed jet quarter firstClock targetRow targetColumn :=
  Eq.mp (congrArg₂ (Sample seed jet quarter firstClock) rows columns) sample

/-- Exact cell transports preserve the original signed sample term. -/
private theorem transportSample_term {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
    {jet : PolynomialJet first} {row column targetRow targetColumn : Cell}
    (rows : row = targetRow) (columns : column = targetColumn)
    (sample : Sample seed jet quarter firstClock row column) :
    (transportSample rows columns sample).term = sample.term := by
  cases rows
  cases columns
  rfl

/-- Read the cached original sample at the specified ordered indices on its dyadic grid. -/
public def sampleAt (reading : CurvatureObservation seed depth firstClock quarter)
    (row column : Fin (2 ^ depth)) :
    Sample seed reading.jet quarter firstClock
      (Cell.dyadicCell QuarterPeriod.span depth row) (Cell.dyadicCell QuarterPeriod.span depth column) :=
  transportSample (reading.originalCell_eq row) (reading.originalCell_eq column)
    ((reading.samples.get (reading.originalIndex row)).get (reading.originalIndex column))

/-- The original sample term has the same signed value under the dyadic indices. -/
private theorem sampleAt_term (reading : CurvatureObservation seed depth firstClock quarter)
    (row column : Fin (2 ^ depth)) :
    (reading.sampleAt row column).term =
      ((reading.samples.get (reading.originalIndex row)).get (reading.originalIndex column)).term :=
  transportSample_term (reading.originalCell_eq row) (reading.originalCell_eq column) _

/-- The radially weighted quarter sample at one exact dyadic pair. -/
private def weightedSampleAt (reading : CurvatureObservation seed depth firstClock quarter)
    (row column : Fin (2 ^ depth)) : Rational :=
  let sample := reading.sampleAt row column
  sample.parameter.x * sample.quarterRead

/-- The retained normalized value is the same signed product reading over its original dyadic indices. -/
private theorem value_eq_squareRead (reading : CurvatureObservation seed depth firstClock quarter) :
    reading.value = squareRead depth reading.weightedSampleAt / quarter.fullTurnDenominator := by
  rw [reading.value_eq]
  apply congrArg (· / quarter.fullTurnDenominator)
  unfold squareRead weightedRead
  calc
    _ = sumFin (fun row : Fin (2 ^ depth) => sumFin (fun column : Fin reading.cells.length =>
          ((reading.samples.get (reading.originalIndex row)).get column).term)) :=
      (sumFin_cast reading.spatialCount.symm _).symm
    _ = sumFin (fun row : Fin (2 ^ depth) => sumFin (fun column => (reading.sampleAt row column).term)) := by
      apply sumFin_congr
      intro row
      refine (sumFin_cast reading.spatialCount.symm
        (fun column => ((reading.samples.get (reading.originalIndex row)).get column).term)).symm.trans ?_
      exact sumFin_congr (fun column => (reading.sampleAt_term row column).symm)
    _ = _ := by
      apply sumFin_congr
      intro row
      rw [← Purelib.Algebra.FiniteSum.Fin.sumFin_mul_left]
      apply sumFin_congr
      intro column
      rw [Sample.term_factor]
      unfold weightedSampleAt
      ring1

/-- The actual fine tag remains inside its original coarse ancestor cell. -/
private theorem refinedMidpoint_inside (depth extra : Nat) (fine : Fin (2 ^ (depth + extra))) :
    (Cell.dyadicPart QuarterPeriod.span depth (Cell.dyadicParent depth extra fine)).Contains
      (Cell.dyadicCell QuarterPeriod.span (depth + extra) fine).midpoint := by
  have refines := Cell.dyadicChild_refines QuarterPeriod.span depth extra
    (Cell.dyadicParent depth extra fine) (Cell.dyadicOffset depth extra fine)
  rw [Cell.dyadicChild_parent_offset] at refines
  have tag := Cell.dyadicCell_midpoint_inside QuarterPeriod.span (depth + extra) fine
  exact ⟨refines.1.trans tag.1, tag.2.trans refines.2⟩

/-- On the original unit span, the retained coarse width is the stated half power. -/
private theorem spatial_width (depth : Nat) (index : Fin (2 ^ depth)) :
    (Cell.dyadicPart QuarterPeriod.span depth index).width = (1 / 2 : Rational) ^ depth := by
  rw [Cell.dyadicPart_width]
  change (1 - 0) * (1 / 2 : Rational) ^ depth = _
  ring1

/-- All original fine and coarse samples use their same cached signed quadrature and their same leaf jet.

Each exact fine dyadic tag is compared with the midpoint of its own original
coarse ancestor rectangle. The original descendant weights have the same total
as that rectangle, and a common squared denominator floor at the actual
retained tags gives the signed full-face geometric allowance.
-/
public theorem valueGap_le_refinement
    (initial : CurvatureObservation seed depth firstClock quarter)
    (last : CurvatureObservation seed (depth + extra) lastClock quarter)
    (sameFirst : initial.first = last.first) (sameJet : HEq initial.jet last.jet)
    {floor : Rational} (variation : WeightedVariation (weightedInputRadiusSq initial.jet) floor)
    (earlyDeep : depth ≤ firstClock) (lateDeep : depth ≤ lastClock)
    (earlyFloor : ∀ row column cell, cell ∈ quarter.cells →
      floor ≤ ((initial.sampleAt row column).periodInput cell.start).denominator ^ 2)
    (lateFloor : ∀ row column cell, cell ∈ quarter.cells →
      floor ≤ ((last.sampleAt row column).periodInput cell.start).denominator ^ 2) :
    Fraction.abs (initial.value - last.value) ≤
      ((1 + variation.rate * weightedInputRateSq initial.jet) * (1 / 2 : Rational) ^ depth) /
        quarter.fullTurnDenominator := by
  let error := (1 + variation.rate * weightedInputRateSq initial.jet) * (1 / 2 : Rational) ^ depth
  have pair (row column : Fin (2 ^ (depth + extra))) :
      Fraction.abs (initial.weightedSampleAt (Cell.dyadicParent depth extra row)
        (Cell.dyadicParent depth extra column) - last.weightedSampleAt row column) ≤ error := by
    rcases initial with ⟨firstRanges, firstJet, firstCells, firstCellEq, firstSamples, firstValue, firstValueEq⟩
    rcases last with ⟨lastRanges, lastJet, lastCells, lastCellEq, lastSamples, lastValue, lastValueEq⟩
    cases sameFirst
    cases eq_of_heq sameJet
    let before : CurvatureObservation seed depth firstClock quarter :=
      ⟨firstRanges, firstJet, firstCells, firstCellEq, firstSamples, firstValue, firstValueEq⟩
    let after : CurvatureObservation seed (depth + extra) lastClock quarter :=
      ⟨firstRanges, firstJet, lastCells, lastCellEq, lastSamples, lastValue, lastValueEq⟩
    let parentRow := Cell.dyadicParent depth extra row
    let parentColumn := Cell.dyadicParent depth extra column
    let scale := Cell.dyadicPart QuarterPeriod.span depth parentRow
    let chord := Cell.dyadicPart QuarterPeriod.span depth parentColumn
    let left := before.sampleAt parentRow parentColumn
    let right := after.sampleAt row column
    have leftScale : scale.Contains left.parameter.x := by
      rw [left.parameter_eq, tag_eq]
      exact Cell.dyadicCell_midpoint_inside QuarterPeriod.span depth parentRow
    have leftChord : chord.Contains left.parameter.y := by
      rw [left.parameter_eq, tag_eq]
      exact Cell.dyadicCell_midpoint_inside QuarterPeriod.span depth parentColumn
    have rightScale : scale.Contains right.parameter.x := by
      rw [right.parameter_eq, tag_eq]
      exact refinedMidpoint_inside depth extra row
    have rightChord : chord.Contains right.parameter.y := by
      rw [right.parameter_eq, tag_eq]
      exact refinedMidpoint_inside depth extra column
    have grid : radialRectangleBudget scale chord ≤ 5 * (1 / 2 : Rational) ^ depth := by
      rw [radialRectangleBudget_eq, spatial_width depth parentRow, spatial_width depth parentColumn]
      exact le_of_eq (by ring1)
    exact left.weightedQuarterGap_le right variation depth
      (earlyDeep.trans (Nat.le_add_left _ _)) (lateDeep.trans (Nat.le_add_left _ _))
      scale chord (Cell.dyadicPart_refines QuarterPeriod.span depth parentRow)
      (Cell.dyadicPart_refines QuarterPeriod.span depth parentColumn)
      leftScale rightScale leftChord rightChord (spatial_width depth parentRow).le grid
      (earlyFloor parentRow parentColumn) (lateFloor row column)
  have raw := squareRead_gap depth extra initial.weightedSampleAt last.weightedSampleAt pair
  let denominator := quarter.fullTurnDenominator
  have positive : 0 < denominator :=
    (by decide +kernel : (0 : Rational) < 4).trans_le quarter.four_le_fullTurnDenominator
  let left := squareRead depth initial.weightedSampleAt
  let right := squareRead (depth + extra) last.weightedSampleAt
  rw [initial.value_eq_squareRead, last.value_eq_squareRead]
  change Fraction.abs (left / denominator - right / denominator) ≤ error / denominator
  have split : left / denominator - right / denominator = (left - right) * denominator⁻¹ := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [split, Bounds.Abs.abs_mul_direct,
    Bounds.Abs.abs_of_nonnegative (Field.inv_pos_direct positive).le, ← Fraction.Field.div_eq_mul_inv_direct]
  exact Field.divide_mono raw positive

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation
