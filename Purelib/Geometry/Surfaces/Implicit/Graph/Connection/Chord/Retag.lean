module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Connection.Chord.Period
import Purelib.Geometry.Surfaces.Implicit.GaussMap.Area.Chord
-- Reduce only the measured defect and oriented triangle formula to known chord determinants.
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Source-space remainder for implicit graph slope-chord retagging -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.FirstAxisConnection

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_mul_direct abs_of_nonnegative)
open Purelib.Geometry.Plane (Point)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {space : Space.Box} {normal : Fin 3}
  {derivatives : DerivativeRanges equation space}

/-- The two original graph slope secants pay one triangle's area retagging.

Both secants retain the original ordered ambient points and anchor
Hessian. The chosen normal axis determines the actual chart projection.
Endpoint uncertainty enters through the level residuals in each slope
budget. The signed area uses half of the determinant allowance.
-/
public def triangleAreaRetagAllowance (patch : Patch equation space normal) (jet : PolynomialJet derivatives)
    (anchor first last : Fin 3 → Rational) (radius diameter floor firstResidual lastResidual : Rational) : Rational :=
  let read := slopeTag derivatives normal
  let firstSlope := Point.Vector.displacement (read anchor) (read first)
  let lastSlope := Point.Vector.displacement (read anchor) (read last)
  let firstSource := Point.Vector.displacement (patch.project anchor) (patch.project first)
  let lastSource := Point.Vector.displacement (patch.project anchor) (patch.project last)
  let gradient := PolynomialJet.gradient derivatives normal anchor
  let matrix := hessian gradient.s (jet.hessian normal anchor) (read anchor)
  GaussMap.chordDeterminantAllowance firstSlope lastSlope
    (hessianPrediction matrix firstSource.x firstSource.y)
    (hessianPrediction matrix lastSource.x lastSource.y)
    (slopeSampleBudget jet normal anchor radius diameter floor firstResidual)
    (slopeSampleBudget jet normal anchor radius diameter floor lastResidual) / 2

attribute [local irreducible] slope hessian hessianPrediction slopeSampleBudget
  affineCoefficient incrementCoefficient in
/-- Checked base motion and level residuals bound the exact signed area retagging.

The slope secant law works in the original patch's cyclic transverse
axes. Every bound belongs to the same ambient box and the same
three tags. Regularity is supplied by a common positive pivot floor.
-/
public theorem triangleAreaDefect_le_retagAllowance (patch : Patch equation space normal)
    (jet : PolynomialJet derivatives) {anchor first last : Fin 3 → Rational}
    (anchorInside : space.Contains anchor) (firstInside : space.Contains first) (lastInside : space.Contains last)
    {radius diameter floor anchorResidual firstResidual lastResidual : Rational}
    (magnitudes : ∀ axis, (space.axis axis).magnitude ≤ radius)
    (firstGap : ∀ axis, Fraction.abs (first axis - anchor axis) ≤ diameter)
    (lastGap : ∀ axis, Fraction.abs (last axis - anchor axis) ≤ diameter)
    (anchorSmall : Fraction.abs (equation.eval anchor) ≤ anchorResidual)
    (firstSmall : Fraction.abs (equation.eval first) ≤ firstResidual)
    (lastSmall : Fraction.abs (equation.eval last) ≤ lastResidual)
    (positive : 0 < floor)
    (anchorPivot : floor ≤ Fraction.abs (PolynomialJet.gradient derivatives normal anchor).s)
    (firstPivot : floor ≤ Fraction.abs (PolynomialJet.gradient derivatives normal first).s)
    (lastPivot : floor ≤ Fraction.abs (PolynomialJet.gradient derivatives normal last).s) :
    triangleAreaDefect patch jet anchor first last ≤
      triangleAreaRetagAllowance patch jet anchor first last radius diameter floor
        (firstResidual + anchorResidual) (lastResidual + anchorResidual) := by
  let read := slopeTag derivatives normal
  let u := Point.Vector.displacement (read anchor) (read first)
  let v := Point.Vector.displacement (read anchor) (read last)
  let a := Point.Vector.displacement (patch.project anchor) (patch.project first)
  let b := Point.Vector.displacement (patch.project anchor) (patch.project last)
  let gradient := PolynomialJet.gradient derivatives normal anchor
  let matrix := hessian gradient.s (jet.hessian normal anchor) (read anchor)
  let p := hessianPrediction matrix a.x a.y
  let q := hessianPrediction matrix b.x b.y
  let firstFee := slopeSampleBudget jet normal anchor radius diameter floor (firstResidual + anchorResidual)
  let lastFee := slopeSampleBudget jet normal anchor radius diameter floor (lastResidual + anchorResidual)
  have firstError := abs_slopeSampleError_le_of_pivots jet normal anchorInside firstInside magnitudes
    firstGap anchorSmall firstSmall positive anchorPivot firstPivot
  have lastError := abs_slopeSampleError_le_of_pivots jet normal anchorInside lastInside magnitudes
    lastGap anchorSmall lastSmall positive anchorPivot lastPivot
  have firstBound : Fraction.abs (u.x - p.x) ≤ firstFee.x ∧ Fraction.abs (u.y - p.y) ≤ firstFee.y :=
    firstError
  have lastBound : Fraction.abs (v.x - q.x) ≤ lastFee.x ∧ Fraction.abs (v.y - q.y) ≤ lastFee.y :=
    lastError
  have det := GaussMap.abs_chordDeterminant_sub_le firstBound.1 firstBound.2 lastBound.1 lastBound.2
  have prediction : GaussMap.chordDeterminant p q = matrix.determinant * GaussMap.chordDeterminant a b :=
    GaussMap.chordDeterminant_hessianPrediction matrix a b
  rw [prediction] at det
  have halfNonnegative := (Field.inv_pos_direct (by decide +kernel : (0 : Rational) < 2)).le
  have paid := Arithmetic.mul_le_mul_of_nonneg_right_direct det halfNonnegative
  change Fraction.abs (GaussMap.chordDeterminant u v / 2 -
    matrix.determinant * (GaussMap.chordDeterminant a b / 2)) ≤
    GaussMap.chordDeterminantAllowance u v p q firstFee lastFee / 2
  simp only [-eq_self, Fraction.Field.div_eq_mul_inv_direct]
  rw [show GaussMap.chordDeterminant u v * (2 : Rational)⁻¹ -
    matrix.determinant * (GaussMap.chordDeterminant a b * (2 : Rational)⁻¹) =
    (GaussMap.chordDeterminant u v - matrix.determinant * GaussMap.chordDeterminant a b) * (2 : Rational)⁻¹
      by ring1, abs_mul_direct, abs_of_nonnegative halfNonnegative]
  exact paid

end Purelib.Geometry.Surfaces.Implicit.Graph.FirstAxisConnection
