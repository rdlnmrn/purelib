module

public import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary
public import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Integration.Path.Dyadic.DyadicPairedAreaRefinement
import Purelib.Integration.Periods.DyadicBilinearBoundaryRibbon
import Purelib.Tactic.Ring

/-! # Paired wedge correction on the physical chord of a retained affine fan -/

namespace Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_eq_canonical normSq_neg normSq_nonneg)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary (verticalBoundary)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
  (denseLipschitzBound denseLipschitzBound_pos normSq_eval_sub_eval_le_denseLipschitzBound)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint edgeArea)
open Purelib.Integration.Periods.DyadicBilinearBoundaryRibbon
  (dyadicArea dyadicArea_congr verticalBoundary_eq_dyadicArea)
open Purelib.Integration.Path.Dyadic.DyadicPairedAreaRefinement (dyadicArea_chord_bound)

/-- A centered primitive difference on the actual chord retains the physical affine movement factor. -/
private theorem centeredChord_le
    (value : CoefficientPolynomial) {box : Box} (center first last : Canonical)
    (firstInside : box.Contains first) (lastInside : box.Contains last)
    {source target slope : Rational}
    (sourceInside : 0 ≤ source ∧ source ≤ 1) (targetInside : 0 ≤ target ∧ target ≤ 1)
    (slopeBound : denseLipschitzBound value box ≤ slope) :
    let point := Affine.line first (last - first)
    normSq ((value.eval (point source) - value.eval center) - (value.eval (point target) - value.eval center)) ≤
      (slope * normSq (last - first)) * (source - target) ^ 2 := by
  intro point
  have movement := normSq_eval_sub_eval_le_denseLipschitzBound value
    (Box.contains_line firstInside lastInside sourceInside) (Box.contains_line firstInside lastInside targetInside)
  have displacement : normSq (point source - point target) =
      normSq (last - first) * (source - target) ^ 2 := Affine.normSq_line_sub first (last - first) source target
  have centerRead : (value.eval (point source) - value.eval center) -
      (value.eval (point target) - value.eval center) = value.eval (point source) - value.eval (point target) := by
    ring1
  rw [centerRead]
  exact (movement.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct slopeBound
    (normSq_nonneg (point source - point target)))).trans_eq (by rw [displacement]; ring1)

/-- Refining the peripheral side of one affine fan sector pays only the original chord quadrance squared.

The two actual dense primitives retain their own boxes and a shared
coordinate chord. Centering uses the same apex at all depths. The
difference is the original signed trapezoid minus its refined reading.
-/
public theorem pairedRimCorrection_le {p q : CoefficientPolynomial} {leftBox rightBox : Box}
    (left : DensePrimitive p leftBox) (right : DensePrimitive q rightBox) (apex first last : Canonical)
    (leftFirst : leftBox.Contains first) (leftLast : leftBox.Contains last)
    (rightFirst : rightBox.Contains first) (rightLast : rightBox.Contains last) (depth : Nat) :
    let value (point : Canonical) : PrimitivePoint :=
      ⟨left.value.eval point - left.value.eval apex, right.value.eval point - right.value.eval apex⟩
    let sector (clock : Canonical) := value (Affine.Triangle.point apex first last clock.re clock.im)
    let slope := max (denseLipschitzBound left.value leftBox) (denseLipschitzBound right.value rightBox)
    normSq (edgeArea (value first) (value last) - verticalBoundary sector depth 0 1 1) ≤
      (4 * slope ^ 2) * (normSq (last - first)) ^ 2 := by
  intro value sector slope
  let point := Affine.line first (last - first)
  let trace := fun clock => value (point clock)
  let movement := slope * normSq (last - first)
  have nonnegative : 0 ≤ slope :=
    (denseLipschitzBound_pos left.value leftBox).le.trans (Basic.le_max_left _ _)
  have movementNonnegative : 0 ≤ movement := Arithmetic.mul_nonneg_direct nonnegative (normSq_nonneg _)
  have verticalRead : verticalBoundary sector depth 0 1 1 =
      dyadicArea trace depth 0 1 :=
    (verticalBoundary_eq_dyadicArea sector depth 0 1 1).trans
      (dyadicArea_congr (fun clock => congrArg value (Affine.Triangle.point_one apex first last clock)) depth 0 1)
  have estimate := dyadicArea_chord_bound trace (lower := 0) (upper := 1) movementNonnegative
    (fun source target sourceInside targetInside => by
      exact ⟨(normSq_eq_canonical _).symm.trans_le
        ((centeredChord_le left.value apex first last leftFirst leftLast targetInside sourceInside
          (slopeBound := Basic.le_max_left _ _)).trans_eq (by ring1)),
        (normSq_eq_canonical _).symm.trans_le
          ((centeredChord_le right.value apex first last rightFirst rightLast targetInside sourceInside
            (slopeBound := Basic.le_max_right _ _)).trans_eq (by ring1))⟩)
    depth (first := 0) (last := 1) (by decide) (by decide) (by decide)
  have firstRead : trace 0 = value first := congrArg value (Affine.line_zero first (last - first))
  have lastRead : trace 1 = value last := congrArg value (Affine.line_one first last)
  rw [firstRead, lastRead, ← verticalRead] at estimate
  have orientation : edgeArea (value first) (value last) - verticalBoundary sector depth 0 1 1 =
      -(verticalBoundary sector depth 0 1 1 - edgeArea (value first) (value last)) := by ring1
  rw [orientation, normSq_neg]
  exact estimate.trans_eq (by unfold movement; ring1)

end Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive
