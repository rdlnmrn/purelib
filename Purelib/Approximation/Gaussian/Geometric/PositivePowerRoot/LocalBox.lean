module

public import Purelib.Approximation.Gaussian.Geometric.PositivePowerRoot
public import Purelib.Polynomial.Power.Gaussian.Reality.Sides
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Tactic.Ring

/-!
# A positive cubic-gap box at a paid real-root sample

The retained positive lower bound chooses the same rational box width
at every reference stage. A finite comparison with its actual scaled
ray sample places normalized readings of the other original program
inside the resulting cubic-gap box.
-/

public section

namespace Purelib.Approximation.Gaussian.Geometric.PositivePowerRoot

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Gaussian.Equivalence (Comparison)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Square.Centered
open Purelib.Polynomial.Power.Gaussian.Reality (cubicGap)

variable {radicand : Rational} {degree : Nat.Positive.RootDegree}

/-- The common half-width paid by the retained real-root floor is positive. -/
private theorem boxWidth_pos (root : PositivePowerRoot radicand degree) :
    0 < root.lower / 4 :=
  Field.div_pos_direct root.lower_pos (by decide)

/-- Center the cubic-gap box at this exact original positive real-root sample. -/
def cubicBox (root : PositivePowerRoot radicand degree) (referenceIndex : Nat) : Box :=
  BoxTransport.centeredBox (root.geometric.sample referenceIndex) (root.lower / 4)
    (boxWidth_pos root).le

/-- Every paid sample box keeps its lower real coordinate above the common width. -/
private theorem width_le_cubicBox_lower (root : PositivePowerRoot radicand degree) (referenceIndex : Nat) :
    root.lower / 4 ≤ (cubicBox root referenceIndex).xLower := by
  let anchor := root.geometric.sample referenceIndex
  let width := root.lower / 4
  have widthPositive : 0 < width := boxWidth_pos root
  have fourWidths : 4 * width = root.lower :=
    (Rat.Fraction.Field.mul_comm _ _).trans
      (Rat.Fraction.Field.div_mul_cancel_of_ne root.lower 4 (by decide))
  have twoWidths : width + width ≤ anchor.re :=
    (show width + width = 2 * width by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (2 : Rational) ≤ 4) widthPositive.le).trans
        (fourWidths.le.trans (root.sample_lower referenceIndex)))
  exact
    (show width = (width + width) - width by ring1).trans_le
      (Arithmetic.sub_le_sub_right_direct twoWidths width)

/-- The actual real-root sample's box has a nonnegative real lower bound and a strictly positive cubic gap. -/
theorem cubicBox_positive (root : PositivePowerRoot radicand degree) (referenceIndex : Nat) :
    0 ≤ (cubicBox root referenceIndex).xLower ∧ 0 < cubicGap (cubicBox root referenceIndex) := by
  let anchor := root.geometric.sample referenceIndex
  let width := root.lower / 4
  let box := cubicBox root referenceIndex
  have widthPositive : 0 < width := boxWidth_pos root
  have widthLeLower : width ≤ box.xLower := width_le_cubicBox_lower root referenceIndex
  have imaginaryZero : anchor.im = 0 := root.sample_real referenceIndex
  have imagLower : box.yLower ^ 2 = width ^ 2 := by
    change (anchor.im - width) ^ 2 = width ^ 2
    rw [imaginaryZero]
    ring1
  have imagUpper : box.yUpper ^ 2 = width ^ 2 := by
    change (anchor.im + width) ^ 2 = width ^ 2
    rw [imaginaryZero]
    ring1
  have imaginaryBound : max (box.yLower ^ 2) (box.yUpper ^ 2) = width ^ 2 :=
    (congrArg₂ max imagLower imagUpper).trans (Basic.max_self _)
  have square := Arithmetic.pow_le_pow_direct widthPositive.le widthLeLower 2
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct square (by decide : (0 : Rational) ≤ 3)
  have bound : 2 * width ^ 2 ≤ cubicGap box :=
    (show 2 * width ^ 2 = 3 * width ^ 2 - width ^ 2 by ring1).trans_le
      ((Arithmetic.sub_le_sub_right_direct scaled (width ^ 2)).trans_eq
        (congrArg (fun value : Rational => 3 * box.xLower ^ 2 - value) imaginaryBound.symm))
  exact ⟨widthPositive.le.trans widthLeLower,
    (Arithmetic.mul_pos_direct (by decide) (Arithmetic.pow_pos_direct widthPositive 2)).trans_le bound⟩

/-- The finite comparison target that pays the box after the same exact inverse scaling. -/
def cubicBoxTolerance (root : PositivePowerRoot radicand degree) (corner : Canonical) : Rational :=
  (root.lower / 4) ^ 2 / normSq corner⁻¹

/-- The positive real-root floor and nonzero corner give a positive finite box request. -/
theorem cubicBoxTolerance_positive (root : PositivePowerRoot radicand degree)
    {corner : Canonical} (nonzero : corner ≠ 0) : 0 < cubicBoxTolerance root corner :=
  Field.div_pos_direct (Arithmetic.pow_pos_direct (boxWidth_pos root) 2)
    (Gaussian.Norm.Basic.normSq_pos (Gaussian.Field.inv_ne_zero_direct nonzero))

/-- Recover the normalized difference from the original reference's exact scaled reading. -/
private theorem normalized_sub {actual ray anchor corner : Canonical} (nonzero : corner ≠ 0)
    (reference : ray = anchor * corner) :
    actual * corner⁻¹ - anchor = (actual - ray) * corner⁻¹ := by
  have scalar := Gaussian.Basic.Canonical.mul_inv_cancel corner nonzero
  have restored : ray * corner⁻¹ = anchor := by
    calc
      _ = (anchor * corner) * corner⁻¹ := congrArg (· * corner⁻¹) reference
      _ = anchor * (corner * corner⁻¹) := Gaussian.Basic.mul_assoc _ _ _
      _ = anchor := (congrArg (anchor * ·) scalar).trans (Gaussian.Basic.mul_one anchor)
  calc
    _ = actual * corner⁻¹ - ray * corner⁻¹ := congrArg (actual * corner⁻¹ - ·) restored.symm
    _ = _ := by ring1

/-- Every later original reading of the paid program normalizes into the box of its same paid ray reference.

The comparison retains both independently selected sample indices. Its
right index selects the actual real-root sample and the displayed ray
sample at that same clock. This gives box containment for all later
readings of the supplied original program.
-/
theorem normalize_into_cubicBox (root : PositivePowerRoot radicand degree)
    (corner : Canonical) (nonzero : corner ≠ 0)
    (actual ray : GeometricApproximation) (ray_eq : ray = root.geometric.mul (.exact corner))
    {actualStart rayStart : Nat}
    (paid : Comparison actual.toApproximation ray.toApproximation actualStart rayStart
      (cubicBoxTolerance root corner))
    {stage : Nat} (later : paid.leftIndex ≤ stage) :
    (cubicBox root paid.rightIndex).Contains (actual.sample stage * corner⁻¹) := by
  let width := root.lower / 4
  let referenceIndex := paid.rightIndex
  let anchor := root.geometric.sample referenceIndex
  let raySample := ray.sample referenceIndex
  let sample := actual.sample stage
  have rayRead : raySample = anchor * corner :=
    (congrArg (fun value : GeometricApproximation => value.sample referenceIndex) ray_eq).trans
      ((GeometricApproximation.mul_sample root.geometric (.exact corner) referenceIndex).trans
        (congrArg (anchor * ·) (GeometricApproximation.exact_sample corner referenceIndex)))
  have proximity : normSq (sample - raySample) ≤ width ^ 2 / normSq corner⁻¹ :=
    (paid.close later (Nat.le_refl _)).le
  have inversePositive := Gaussian.Norm.Basic.normSq_pos (Gaussian.Field.inv_ne_zero_direct nonzero)
  have paidWidth : (width ^ 2 / normSq corner⁻¹) * normSq corner⁻¹ = width ^ 2 :=
    Rat.Fraction.Field.div_mul_cancel_of_ne _ _ inversePositive.ne'
  have insideWidth : normSq (sample * corner⁻¹ - anchor) ≤ width ^ 2 :=
    (congrArg normSq (normalized_sub nonzero rayRead)).trans_le
      ((Gaussian.Norm.Basic.normSq_mul _ _).trans_le
        ((Arithmetic.mul_le_mul_of_nonneg_right_direct proximity inversePositive.le).trans_eq paidWidth))
  exact centeredBox_contains_of_normSq_sub_le (boxWidth_pos root).le insideWidth

/-- The same cubic box for every incident comparison of the original positive root.

The real upper bound comes from the retained geometric program's squared
center bound. The other three sides depend only on the original positive
lower bound and common width.
-/
def uniformCubicBox (root : PositivePowerRoot radicand degree) : Box :=
  let width := root.lower / 4
  have widthPositive : 0 < width := boxWidth_pos root
  have capNonnegative : 0 ≤ 1 + root.geometric.centerBound :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (by decide : (0 : Rational) ≤ 1) root.geometric.centerBound_nonneg)
  { xLower := width
    xUpper := (1 + root.geometric.centerBound) + width
    yLower := -width
    yUpper := width
    x_valid := (show width = 0 + width by ring1).trans_le
      (Arithmetic.add_le_add_direct capNonnegative (Basic.le_refl width))
    y_valid := ((Arithmetic.neg_le_neg_direct widthPositive.le).trans_eq (by ring1)).trans widthPositive.le }

/-- The uniform box has a positive real lower bound and the common positive cubic factor. -/
theorem uniformCubicBox_positive (root : PositivePowerRoot radicand degree) :
    0 ≤ (uniformCubicBox root).xLower ∧ 0 < cubicGap (uniformCubicBox root) := by
  let width := root.lower / 4
  have positive : 0 < width := boxWidth_pos root
  have gapRead : cubicGap (uniformCubicBox root) = 2 * width ^ 2 := by
    change 3 * width ^ 2 - max ((-width) ^ 2) (width ^ 2) = 2 * width ^ 2
    rw [show (-width) ^ 2 = width ^ 2 by ring1, Basic.max_self]
    ring1
  exact ⟨positive.le, (Arithmetic.mul_pos_direct (by decide) (Arithmetic.pow_pos_direct positive 2)).trans_eq
    gapRead.symm⟩

/-- Every actual real-root sample's coordinate is bounded by its same retained global squared bound plus one. -/
private theorem sample_real_upper (root : PositivePowerRoot radicand degree) (stage : Nat) :
    (root.geometric.sample stage).re ≤ 1 + root.geometric.centerBound := by
  let point := root.geometric.sample stage
  let cap := root.geometric.centerBound
  by_cases small : point.re ≤ 1
  · exact small.trans ((show (1 : Rational) = 1 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) root.geometric.centerBound_nonneg))
  · have oneLe : (1 : Rational) ≤ point.re := (Arithmetic.lt_of_not_ge_direct small).le
    have realSquare : point.re ^ 2 ≤ normSq point :=
      (show point.re ^ 2 = point.re ^ 2 + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.sq_nonneg_direct _))
    calc
      _ = point.re * 1 := by ring1
      _ ≤ point.re * point.re := Arithmetic.mul_le_mul_of_nonneg_left_direct oneLe (by
        exact (show (0 : Rational) ≤ 1 by decide).trans oneLe)
      _ = point.re ^ 2 := by ring1
      _ ≤ cap := realSquare.trans (root.geometric.sample_bounded stage)
      _ ≤ _ := (show cap = 0 + cap by ring1).trans_le
        (Arithmetic.add_le_add_direct (by decide : (0 : Rational) ≤ 1) (Basic.le_refl _))

/-- Each same paid reference box refines the uniform cubic box of the original positive root. -/
theorem cubicBox_refines_uniform (root : PositivePowerRoot radicand degree) (referenceIndex : Nat) :
    (cubicBox root referenceIndex).Refines (uniformCubicBox root) := by
  let width := root.lower / 4
  have lower := width_le_cubicBox_lower root referenceIndex
  have upper := Arithmetic.add_le_add_direct (sample_real_upper root referenceIndex) (Basic.le_refl width)
  have zero := root.sample_real referenceIndex
  have imaginaryLower : -width = (cubicBox root referenceIndex).yLower :=
    (show -width = 0 - width by ring1).trans (congrArg (fun value : Rational => value - width) zero.symm)
  have imaginaryUpper : (cubicBox root referenceIndex).yUpper = width :=
    (congrArg (fun value : Rational => value + width) zero).trans (by ring1)
  exact ⟨lower, upper, imaginaryLower.le, imaginaryUpper.le⟩

/-- Every later normalized reading enters the same cubic-gap box, independently of the paid reference index. -/
theorem normalize_into_uniformCubicBox (root : PositivePowerRoot radicand degree)
    (corner : Canonical) (nonzero : corner ≠ 0)
    (actual ray : GeometricApproximation) (ray_eq : ray = root.geometric.mul (.exact corner))
    {actualStart rayStart : Nat}
    (paid : Comparison actual.toApproximation ray.toApproximation actualStart rayStart
      (cubicBoxTolerance root corner))
    {stage : Nat} (later : paid.leftIndex ≤ stage) :
    (uniformCubicBox root).Contains (actual.sample stage * corner⁻¹) :=
  (cubicBox_refines_uniform root paid.rightIndex).contains
    (normalize_into_cubicBox root corner nonzero actual ray ray_eq paid later)

end Purelib.Approximation.Gaussian.Geometric.PositivePowerRoot
