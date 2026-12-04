module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Observation
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling.Spatial
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Integration.Partition.Interval.Dyadic
import Purelib.Tactic.Ring

/-! # Spatial comparison of the original radial-face tags

The original polynomial radial map has an explicit rational modulus for
its three convex coefficients. The exact common parameter rectangle
pays this modulus before the original normalized fiber comparison.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation

open Purelib.Algebra.FiniteSum.Fin (sumFin_succ)
open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative abs_sub_comm_direct)
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights}

/-- Retain the same radial coefficient family with its certified closed-square bounds. -/
@[expose] public def radialConvexWeights (point : Point Rational)
    (scaleInside : QuarterPeriod.span.Contains point.x) (chordInside : QuarterPeriod.span.Contains point.y) :
    ConvexWeights :=
  ⟨radialWeights point, radialWeights_nonnegative point scaleInside chordInside, radialWeights_total point⟩

/-- A product change in the original unit-square factors costs at most both coordinate changes. -/
private theorem product_gap (first last firstFactor lastFactor : Rational)
    (firstFactorInside : QuarterPeriod.span.Contains firstFactor)
    (lastInside : QuarterPeriod.span.Contains last) :
    Fraction.abs (first * firstFactor - last * lastFactor) ≤
      Fraction.abs (first - last) + Fraction.abs (firstFactor - lastFactor) := by
  have split : first * firstFactor - last * lastFactor =
      (first - last) * firstFactor + last * (firstFactor - lastFactor) := by ring1
  rw [split]
  have expand := abs_add_le_direct ((first - last) * firstFactor) (last * (firstFactor - lastFactor))
  rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative firstFactorInside.1, abs_of_nonnegative lastInside.1] at expand
  apply expand.trans
  exact Arithmetic.add_le_add_direct
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct firstFactorInside.2 (Arithmetic.abs_nonneg_direct _)).trans_eq
      (mul_one _))
    ((Arithmetic.mul_le_mul_of_nonneg_right_direct lastInside.2 (Arithmetic.abs_nonneg_direct _)).trans_eq
      (one_mul _))

/-- The actual radial weights vary with explicit linear rates in the two original square coordinates. -/
public theorem radialWeightGap_le (first last : Point Rational)
    (firstScale : QuarterPeriod.span.Contains first.x) (firstChord : QuarterPeriod.span.Contains first.y)
    (lastScale : QuarterPeriod.span.Contains last.x) (lastChord : QuarterPeriod.span.Contains last.y) :
    weightGap (radialConvexWeights first firstScale firstChord) (radialConvexWeights last lastScale lastChord) ≤
      3 * Fraction.abs (first.x - last.x) + 2 * Fraction.abs (first.y - last.y) := by
  let scaleGap := Fraction.abs (first.x - last.x)
  let chordGap := Fraction.abs (first.y - last.y)
  have origin :
      Fraction.abs ((1 - first.x) - (1 - last.x)) = scaleGap := by
    rw [show (1 - first.x) - (1 - last.x) = last.x - first.x by ring1]
    exact abs_sub_comm_direct _ _
  have complement : QuarterPeriod.span.Contains (1 - first.y) := by
    change 0 ≤ 1 - first.y ∧ 1 - first.y ≤ 1
    have nonnegative : 0 ≤ first.y := firstChord.1
    exact ⟨Arithmetic.sub_nonneg_direct firstChord.2,
      (Arithmetic.sub_le_sub_left_direct nonnegative 1).trans_eq (by ring1)⟩
  have middle :
      Fraction.abs (first.x * (1 - first.y) - last.x * (1 - last.y)) ≤ scaleGap + chordGap := by
    have paid := product_gap first.x last.x (1 - first.y) (1 - last.y) complement lastScale
    rw [show (1 - first.y) - (1 - last.y) = last.y - first.y by ring1, abs_sub_comm_direct last.y first.y] at paid
    exact paid
  have finish : Fraction.abs (first.x * first.y - last.x * last.y) ≤ scaleGap + chordGap :=
    product_gap first.x last.x first.y last.y firstChord lastScale
  have readFirst := radialWeights_eq first
  have readLast := radialWeights_eq last
  rw [weightGap_eq]
  repeat rw [sumFin_succ]
  change Fraction.abs (radialWeights first 0 - radialWeights last 0) +
      (Fraction.abs (radialWeights first 1 - radialWeights last 1) +
        (Fraction.abs (radialWeights first 2 - radialWeights last 2) + 0)) ≤ _
  rw [readFirst.1, readFirst.2.1, readFirst.2.2, readLast.1, readLast.2.1, readLast.2.2, origin, add_zero]
  exact (Arithmetic.add_le_add_direct (Basic.le_refl scaleGap)
    (Arithmetic.add_le_add_direct middle finish)).trans_eq (by ring1)

/-- The original common radial rectangle supplies this explicit convex-weight allowance. -/
public def radialRectangleBudget (scale chord : Bounds) : Rational := 3 * scale.width + 2 * chord.width

/-- The allowance uses the exact two retained source widths. -/
public theorem radialRectangleBudget_eq (scale chord : Bounds) :
    radialRectangleBudget scale chord = 3 * scale.width + 2 * chord.width := (rfl)

/-- Read the original convex weights of a point in a verified closed radial rectangle. -/
@[expose] public def radialConvexWeightsIn (point : Point Rational) {scale chord : Bounds}
    (scaleUnit : scale.Refines QuarterPeriod.span) (chordUnit : chord.Refines QuarterPeriod.span)
    (scaleInside : scale.Contains point.x) (chordInside : chord.Contains point.y) : ConvexWeights :=
  radialConvexWeights point ⟨scaleUnit.1.trans scaleInside.1, scaleInside.2.trans scaleUnit.2⟩
    ⟨chordUnit.1.trans chordInside.1, chordInside.2.trans chordUnit.2⟩

/-- Both tags in the same closed original parameter rectangle are paid by that rectangle's widths. -/
public theorem radialRectangle_pay (first last : Point Rational) (scale chord : Bounds)
    (scaleUnit : scale.Refines QuarterPeriod.span) (chordUnit : chord.Refines QuarterPeriod.span)
    (firstScale : scale.Contains first.x) (firstChord : chord.Contains first.y)
    (lastScale : scale.Contains last.x) (lastChord : chord.Contains last.y) :
        weightGap (radialConvexWeightsIn first scaleUnit chordUnit firstScale firstChord)
      (radialConvexWeightsIn last scaleUnit chordUnit lastScale lastChord) ≤
      radialRectangleBudget scale chord := by
  refine (radialWeightGap_le first last
    ⟨scaleUnit.1.trans firstScale.1, firstScale.2.trans scaleUnit.2⟩
    ⟨chordUnit.1.trans firstChord.1, firstChord.2.trans chordUnit.2⟩
    ⟨scaleUnit.1.trans lastScale.1, lastScale.2.trans scaleUnit.2⟩
    ⟨chordUnit.1.trans lastChord.1, lastChord.2.trans chordUnit.2⟩).trans ?_
  exact Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (scale.abs_sub_le_width firstScale lastScale)
      (show (0 : Rational) ≤ 3 by decide +kernel))
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (chord.abs_sub_le_width firstChord lastChord)
      (show (0 : Rational) ≤ 2 by decide +kernel))

/-- A genuine pair of original dyadic cells gives the exact geometrically decreasing rectangle allowance. -/
public theorem radialRectangleBudget_dyadic (depth : Nat) (scale chord : Cell)
    (scaleMember : scale ∈ Cell.dyadic QuarterPeriod.span depth)
    (chordMember : chord ∈ Cell.dyadic QuarterPeriod.span depth) :
    radialRectangleBudget ⟨scale.start, scale.finish, Cell.dyadic_ordered QuarterPeriod.span depth scale scaleMember⟩
        ⟨chord.start, chord.finish, Cell.dyadic_ordered QuarterPeriod.span depth chord chordMember⟩ =
      5 * (1 / 2 : Rational) ^ depth := by
  unfold radialRectangleBudget
  change 3 * scale.signedLength + 2 * chord.signedLength = _
  rw [Cell.dyadic_signedLength QuarterPeriod.span depth scaleMember,
    Cell.dyadic_signedLength QuarterPeriod.span depth chordMember]
  change 3 * ((1 - 0) * (1 / 2 : Rational) ^ depth) + 2 * ((1 - 0) * (1 / 2 : Rational) ^ depth) = _
  ring1

/-- Compare exact original lifted samples of the two actual radial tags in a common original rectangle.

The rectangle supplies the spatial part of the error. The same two original
finite bracket readings contribute the residual and width terms.
-/
public theorem radialTagPointGap_le (seed : FaceLift prepared index weights) (scale chord : Bounds)
    (scaleUnit : scale.Refines QuarterPeriod.span) (chordUnit : chord.Refines QuarterPeriod.span)
    (firstRow firstColumn lastRow lastColumn : Cell)
    (firstScale : scale.Contains (tag firstRow firstColumn).x)
    (firstChord : chord.Contains (tag firstRow firstColumn).y)
    (lastScale : scale.Contains (tag lastRow lastColumn).x)
    (lastChord : chord.Contains (tag lastRow lastColumn).y)
    (initial : (seed.withWeights (radialConvexWeightsIn (tag firstRow firstColumn)
      scaleUnit chordUnit firstScale firstChord)).CrossingSample firstDepth)
    (last : (seed.withWeights (radialConvexWeightsIn (tag lastRow lastColumn)
      scaleUnit chordUnit lastScale lastChord)).CrossingSample lastDepth)
    (axis : Fin 3) :
    Fraction.abs (initial.point axis - last.point axis) ≤
      seed.spatialCoordinateAllowance (radialRectangleBudget scale chord)
        initial.bracket.lowerValue last.bracket.interval.width axis :=
  spatialPointGap_le initial last (radialRectangleBudget scale chord)
    (radialRectangle_pay _ _ scale chord scaleUnit chordUnit firstScale firstChord lastScale lastChord) axis

/-- Original midpoint comparisons shrink with the same dyadic width as both actual clock refinements.

The rectangle-width premise is computed by `radialRectangleBudget_dyadic`
when the tags belong to an original dyadic rectangle at the spatial depth.
-/
public theorem radialTagPointGap_le_halfPower (seed : FaceLift prepared index weights) (scale chord : Bounds)
    (scaleUnit : scale.Refines QuarterPeriod.span) (chordUnit : chord.Refines QuarterPeriod.span)
    (firstRow firstColumn lastRow lastColumn : Cell)
    (firstScale : scale.Contains (tag firstRow firstColumn).x)
    (firstChord : chord.Contains (tag firstRow firstColumn).y)
    (lastScale : scale.Contains (tag lastRow lastColumn).x)
    (lastChord : chord.Contains (tag lastRow lastColumn).y)
    (initial : (seed.withWeights (radialConvexWeightsIn (tag firstRow firstColumn)
      scaleUnit chordUnit firstScale firstChord)).CrossingSample firstDepth)
    (last : (seed.withWeights (radialConvexWeightsIn (tag lastRow lastColumn)
      scaleUnit chordUnit lastScale lastChord)).CrossingSample lastDepth)
    (spatialDepth : Nat) (earlyDeep : spatialDepth ≤ firstDepth) (lateDeep : spatialDepth ≤ lastDepth)
    (gridPaid : radialRectangleBudget scale chord ≤ 5 * (1 / 2 : Rational) ^ spatialDepth) (axis : Fin 3) :
    Fraction.abs (initial.point axis - last.point axis) ≤
      seed.spatialRate axis * (1 / 2 : Rational) ^ spatialDepth :=
  spatialPointGap_le_halfPower initial last spatialDepth earlyDeep lateDeep
    ((radialRectangle_pay _ _ scale chord scaleUnit chordUnit firstScale firstChord lastScale lastChord).trans gridPaid)
    axis

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation
