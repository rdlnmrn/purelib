module

public import Purelib.Integration.Energy.AffineTriangle.DyadicBoundary
public import Purelib.Integration.Energy.AffineTriangle.PrimitiveBox
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Quadratic payment of the original dyadic edge wedge correction -/

namespace Purelib.Integration.Energy.AffineTriangle

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Gaussian
open Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Integration.Energy
open Purelib.Topology.Polygon
open Stokes (PrimitivePoint)

/-- The first half of the same directed edge has one quarter of its original quadrance. -/
public theorem segmentMidpoint_normSq_left (first last : Canonical) :
    normSq (segmentMidpoint first last - first) = (1 / 4 : Rational) * normSq (last - first) := by
  have read := Affine.normSq_line_sub first (last - first) (1 / 2) 0
  rw [Affine.line_zero] at read
  change normSq (segmentMidpoint first last - first) = _ at read ⊢
  exact read.trans ((congrArg (fun value => normSq (last - first) * value)
    (show ((1 / 2 : Rational) - 0) ^ 2 = 1 / 4 by decide)).trans (by ring1))

/-- The last half of the same directed edge has one quarter of its original quadrance. -/
public theorem segmentMidpoint_normSq_right (first last : Canonical) :
    normSq (last - segmentMidpoint first last) = (1 / 4 : Rational) * normSq (last - first) := by
  exact (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans
    ((congrArg (fun middle => normSq (middle - last)) (segmentMidpoint_reverse first last).symm).trans
      ((segmentMidpoint_normSq_left last first).trans
        (congrArg (fun value => (1 / 4 : Rational) * value) (Gaussian.Norm.Bounds.normSq_sub_symm first last))))

/-- Swapping the two outer vertices reverses the signed triangle wedge. -/
private theorem reverse_triangle (first middle last : PrimitivePoint) :
    primitiveTriangleEnergy last middle first = -primitiveTriangleEnergy first middle last := by
  have wedge : Stokes.triangleWedgeArea last middle first = -Stokes.triangleWedgeArea first middle last := by
    unfold Stokes.triangleWedgeArea
    ring1
  unfold primitiveTriangleEnergy
  rw [wedge]
  simp only [Gaussian.Basic.neg_im, Rat.Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The signed correction at one midpoint is the exact original midpoint triangle energy. -/
private theorem edge_split_energy (read : Canonical → PrimitivePoint) (first last : Canonical) :
    let middle := segmentMidpoint first last
    dyadicEdgeEnergy read first middle 0 + dyadicEdgeEnergy read middle last 0 =
      dyadicEdgeEnergy read first last 0 + primitiveTriangleEnergy (read first) (read middle) (read last) := by
  intro middle
  let ab := dyadicEdgeEnergy read first middle 0
  let bc := dyadicEdgeEnergy read middle last 0
  let ac := dyadicEdgeEnergy read first last 0
  have triangle := dyadicTriangleBoundaryEnergy_zero read first middle last
  have reversed := dyadicEdgeEnergy_reverse read first last 0
  have signed : ab + bc + -ac = primitiveTriangleEnergy (read first) (read middle) (read last) :=
    (congrArg (fun closing => ab + bc + closing) reversed).symm.trans triangle
  calc
    _ = ac + (ab + bc + -ac) := by ring1
    _ = _ := congrArg (ac + ·) signed

/-- The full dyadic edge correction is bounded by twice its original polynomial quadrance charge.

Every pair of child segments stays in the original support. Their
quadrances are quarters of the parent's. The ordered midpoint wedge
contributes one additional original quadrance charge at that split.
-/
public theorem dyadicEdgeEnergy_le_corner_add_quadrance (polynomial : CoefficientPolynomial) (box : Box)
    {first last : Canonical} (firstInside : box.Contains first) (lastInside : box.Contains last)
    (depth : Nat) :
    let read := fun point => Polygon.energyPrimitivePoint (polynomial.eval point)
    let slope := Bounds.Box.denseLipschitzBound polynomial box
    dyadicEdgeEnergy read first last depth ≤
      dyadicEdgeEnergy read first last 0 + 2 * slope * normSq (last - first) := by
  intro read slope
  induction depth generalizing first last with
  | zero =>
    have charge : 0 ≤ 2 * slope * normSq (last - first) :=
      Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (by decide) (Bounds.Box.denseLipschitzBound_pos polynomial box).le)
        (normSq_nonneg _)
    exact (show dyadicEdgeEnergy read first last 0 = dyadicEdgeEnergy read first last 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) charge)
  | succ depth previous =>
    let middle := segmentMidpoint first last
    have middleInside : box.Contains middle :=
      Box.contains_line firstInside lastInside (by decide)
    let quadrance := normSq (last - first)
    have firstQuarter : normSq (middle - first) = (1 / 4 : Rational) * quadrance :=
      segmentMidpoint_normSq_left first last
    have lastQuarter : normSq (last - middle) = (1 / 4 : Rational) * quadrance :=
      segmentMidpoint_normSq_right first last
    have middleBound : normSq (middle - last) ≤ quadrance :=
      (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le (lastQuarter.trans_le
        ((Arithmetic.mul_le_mul_of_nonneg_right_direct (show (1 / 4 : Rational) ≤ 1 by decide)
          (normSq_nonneg _)).trans_eq (Rat.Fraction.Field.one_mul _)))
    have fullBound : normSq (first - last) ≤ quadrance :=
      (Gaussian.Norm.Bounds.normSq_sub_symm first last).le
    have lower := polynomial_energy_lower_of_span polynomial box lastInside middleInside firstInside
      middleBound fullBound
    have correction : primitiveTriangleEnergy (read first) (read middle) (read last) ≤ slope * quadrance := by
      have actual := Arithmetic.neg_le_neg_direct lower
      exact ((congrArg Neg.neg (reverse_triangle (read first) (read middle) (read last))).trans
        (by ring1)).symm.le.trans (actual.trans_eq (by ring1))
    have firstHalf := previous firstInside middleInside
    have lastHalf := previous middleInside lastInside
    change dyadicEdgeEnergy read first middle depth + dyadicEdgeEnergy read middle last depth ≤ _
    calc
      _ ≤ (dyadicEdgeEnergy read first middle 0 + 2 * slope * normSq (middle - first)) +
          (dyadicEdgeEnergy read middle last 0 + 2 * slope * normSq (last - middle)) :=
        Arithmetic.add_le_add_direct firstHalf lastHalf
      _ = (dyadicEdgeEnergy read first middle 0 + dyadicEdgeEnergy read middle last 0) + slope * quadrance := by
        rw [firstQuarter, lastQuarter]
        have halves : (2 : Rational) * (1 / 4) + 2 * (1 / 4) = 1 := by decide
        calc
          _ = (dyadicEdgeEnergy read first middle 0 + dyadicEdgeEnergy read middle last 0) +
              (2 * (1 / 4) + 2 * (1 / 4)) * slope * quadrance := by ring1
          _ = _ := by rw [halves]; ring1
      _ = dyadicEdgeEnergy read first last 0 +
          primitiveTriangleEnergy (read first) (read middle) (read last) + slope * quadrance :=
        congrArg (· + slope * quadrance) (edge_split_energy read first last)
      _ ≤ (dyadicEdgeEnergy read first last 0 + slope * quadrance) + slope * quadrance :=
        Arithmetic.add_le_add_right_direct (Arithmetic.add_le_add_direct (Basic.le_refl _) correction) _
      _ = _ := by
        change _ = dyadicEdgeEnergy read first last 0 + 2 * slope * quadrance
        ring1

end Purelib.Integration.Energy.AffineTriangle
