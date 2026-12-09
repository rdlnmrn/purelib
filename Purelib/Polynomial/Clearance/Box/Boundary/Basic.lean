module

public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Geometry.Rational.Box.Boundary
public import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Fraction

open Purelib.Data

open Purelib.Data.Rat

open Purelib

open Purelib.Polynomial

section
@[expose] public section

/-!
# Quantitative clearance on constructive box boundaries

Path certificates on horizontal and vertical lines are converted to geometric
side certificates.  Four finite positive bounds combine by minimum into one
box-boundary certificate.
-/

namespace Purelib.Polynomial.Clearance.Box.Boundary.Basic

set_option genInjectivity false in
/-- A positive squared-norm lower bound on all four sides. -/
structure BoundaryClearance
    (p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial) (box : Geometry.Rational.Box) where
  /-- The common lower bound on boundary evaluation quadrance. -/ bound : Fraction.Rational
  /-- The boundary quadrance bound is positive. -/ positive : 0 < bound
  /-- Every displayed boundary point satisfies the retained quadrance bound. -/ lower : ∀ z : Gaussian.Basic.Canonical,
    Geometry.Rational.Box.Boundary.OnBoxBoundary box z →
    bound ≤ Gaussian.Basic.Canonical.normSq (p.eval z)

constructive_injectivity BoundaryClearance

/-- Boundary clearance makes every displayed boundary evaluation nonzero. -/
theorem BoundaryClearance.eval_ne_zero
    {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {box : Geometry.Rational.Box}
    (clearance : BoundaryClearance p box) {z : Gaussian.Basic.Canonical}
    (boundary : Geometry.Rational.Box.Boundary.OnBoxBoundary box z) : p.eval z ≠ 0 := by
  intro zero
  have lower := clearance.lower z boundary
  rw [zero, Gaussian.Basic.Canonical.normSq_zero] at lower
  exact (not_lt_of_ge lower) clearance.positive

/-- A boundary-clear polynomial is nonzero. -/
theorem BoundaryClearance.isZero_false
    {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {box : Geometry.Rational.Box}
    (clearance : BoundaryClearance p box) : p.isZero = false :=
  Dense.Basic.DensePolynomial.isZero_false_of_eval_ne (clearance.eval_ne_zero (z := ⟨box.xLower, box.yLower⟩)
    ⟨⟨Fraction.Order.Basic.le_refl _, box.x_valid, Fraction.Order.Basic.le_refl _, box.y_valid⟩, Or.inl rfl⟩)

/-- A point of the closed rectangle with residual below the certified floor lies strictly inside. -/
theorem BoundaryClearance.strictContains_of_small {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {box : Geometry.Rational.Box} (c : BoundaryClearance p box) {z : Gaussian.Basic.Canonical}
    (inside : box.Contains z) (small : (p.eval z).normSq < c.bound) : box.StrictContains z :=
  ((Geometry.Rational.Box.Boundary.strict_or_boundary box z).mp inside).resolve_right
    (fun edge => small.not_ge (c.lower z edge))

namespace BoundaryClearance

variable {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {box : Geometry.Rational.Box}

/-- Transport the complete original boundary-clearance certificate to an equal retained rectangle. -/
def castBox (clearance : BoundaryClearance p box) {target : Geometry.Rational.Box} (same : box = target) :
    BoundaryClearance p target := by
  cases same
  exact clearance

/-- Equal-box transport preserves the original cached polynomial quadrance bound. -/
theorem castBox_bound (clearance : BoundaryClearance p box) {target : Geometry.Rational.Box} (same : box = target) :
    (clearance.castBox same).bound = clearance.bound := by
  cases same
  rfl

open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
  (denseLipschitzBound denseLipschitzBound_pos normSq_eval_sub_eval_le_denseLipschitzBound)

/-- A low-residual point retains a uniform near-point allowance inside its same cleared rectangle.

Every boundary evaluation has the actual certificate's lower bound. The
original box Lipschitz estimate excludes crossing a side within the
computed allowance; no root, compactness or point-selection certificate
is required.
-/
theorem contains_of_near_low_residual (clearance : BoundaryClearance p box)
    (slope : Fraction.Rational) (slope_eq : slope = denseLipschitzBound p box)
    {reference point : Gaussian.Basic.Canonical} (inside : box.Contains reference)
    (residual : Gaussian.Norm.Basic.normSq (p.eval reference) ≤ 3 * clearance.bound / 8)
    (near : Gaussian.Norm.Basic.normSq (point - reference) ≤ (clearance.bound / 16) / slope) :
    box.Contains point := by
  have slopePositive : 0 < slope := slope_eq.symm ▸ denseLipschitzBound_pos p box
  have exclude (boundary : Gaussian.Basic.Canonical)
      (onBoundary : Geometry.Rational.Box.Boundary.OnBoxBoundary box boundary)
      (distance : Gaussian.Norm.Basic.normSq (boundary - reference) ≤
        Gaussian.Norm.Basic.normSq (point - reference)) : False := by
    have variation := normSq_eval_sub_eval_le_denseLipschitzBound p onBoundary.1 inside
    have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
      (distance.trans near) slopePositive.le
    have paid : slope * Gaussian.Norm.Basic.normSq (boundary - reference) ≤ clearance.bound / 16 :=
      (Fraction.Field.mul_comm slope _).trans_le
          (scaled.trans_eq (Fraction.Field.div_mul_cancel_of_ne _ _ slopePositive.ne'))
    have values : Gaussian.Norm.Basic.normSq (p.eval boundary - p.eval reference) ≤ clearance.bound / 16 :=
      (variation.trans_eq (congrArg (fun value : Fraction.Rational =>
        value * Gaussian.Norm.Basic.normSq (boundary - reference)) slope_eq.symm)).trans paid
    have identity (first last : Gaussian.Basic.Canonical) : first = last + (first - last) := by ring1
    have bound := Gaussian.Norm.Bounds.normSq_add_le_two
      (p.eval reference) (p.eval boundary - p.eval reference)
    have combined := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct residual values) (by decide : (0 : Fraction.Rational) ≤ 2)
    have scalar (value : Fraction.Rational) : 2 * (3 * value / 8 + value / 16) = value * (7 / 8) := by
      have regroup (value left right : Fraction.Rational) :
          2 * (3 * value * left + value * right) = value * (2 * (3 * left + right)) := by ring1
      have coefficient : (2 : Fraction.Rational) * (3 * (8 : Fraction.Rational)⁻¹ +
          (16 : Fraction.Rational)⁻¹) = 7 / 8 := by decide
      rewrite [Fraction.Field.div_eq_mul_inv_direct (3 * value) 8,
        Fraction.Field.div_eq_mul_inv_direct value 16]
      exact (regroup value 8⁻¹ 16⁻¹).trans (congrArg (fun factor => value * factor) coefficient)
    have strict : clearance.bound * (7 / 8) < clearance.bound :=
      (Order.Arithmetic.mul_lt_mul_of_pos_left_direct clearance.positive
        (by decide : (7 / 8 : Fraction.Rational) < 1)).trans_eq (Fraction.Field.mul_one_direct _)
    have upper : Gaussian.Norm.Basic.normSq (p.eval boundary) < clearance.bound :=
      (congrArg Gaussian.Norm.Basic.normSq (identity (p.eval boundary) (p.eval reference))).trans_le
        (bound.trans (combined.trans_eq (scalar clearance.bound))) |>.trans_lt strict
    have lower : clearance.bound ≤ Gaussian.Norm.Basic.normSq (p.eval boundary) :=
      (clearance.lower boundary onBoundary).trans_eq
        (Gaussian.Norm.Basic.normSq_eq_canonical (p.eval boundary)).symm
    exact (not_lt_of_ge lower) upper
  have canonical_read (value : Gaussian.Basic.Canonical) :
      Gaussian.Norm.Basic.normSq value = value.re * value.re + value.im * value.im :=
    (Gaussian.Norm.Basic.normSq_eq_canonical value).trans rfl
  have components (first last : Gaussian.Basic.Canonical) :
      Gaussian.Norm.Basic.normSq (first - last) =
        (first.re - last.re) * (first.re - last.re) + (first.im - last.im) * (first.im - last.im) :=
    (canonical_read (first - last)).trans
      (congrArg₂ (fun real imaginary : Fraction.Rational => real * real + imaginary * imaginary)
        (Gaussian.Basic.sub_re first last) (Gaussian.Basic.sub_im first last))
  have vertical (x : Fraction.Rational) (value : Gaussian.Basic.Canonical) :
      Gaussian.Norm.Basic.normSq ((⟨x, value.im⟩ : Gaussian.Basic.Canonical) - value) = (value.re - x) ^ 2 := by
    exact (components ⟨x, value.im⟩ value).trans (by ring1)
  have horizontal (y : Fraction.Rational) (value : Gaussian.Basic.Canonical) :
      Gaussian.Norm.Basic.normSq ((⟨value.re, y⟩ : Gaussian.Basic.Canonical) - value) = (value.im - y) ^ 2 := by
    exact (components ⟨value.re, y⟩ value).trans (by ring1)
  have square_reversed (first last : Fraction.Rational) : (first - last) ^ 2 = (last - first) ^ 2 := by ring1
  have xOrder := inside.1.trans inside.2.1
  have yOrder := inside.2.2.1.trans inside.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases left : box.xLower ≤ point.re
    · exact left
    · have crossing := Order.Arithmetic.lt_of_not_ge_direct left
      have lower := Gaussian.Norm.Bounds.sq_le_normSq_sub_of_real_forward
        (left := reference) (right := point)
        (Order.Arithmetic.sub_nonneg_direct inside.1)
        (Order.Arithmetic.sub_le_sub_left_direct crossing.le reference.re)
      have distance := (vertical box.xLower reference).trans_le
        (lower.trans_eq (Gaussian.Norm.Bounds.normSq_sub_symm reference point))
      exact False.elim (exclude ⟨box.xLower, reference.im⟩
        ⟨⟨Fraction.Order.Basic.le_refl _, xOrder, inside.2.2.1, inside.2.2.2⟩, Or.inl rfl⟩ distance)
  · by_cases right : point.re ≤ box.xUpper
    · exact right
    · have crossing := Order.Arithmetic.lt_of_not_ge_direct right
      have lower := Gaussian.Norm.Bounds.sq_le_normSq_sub_of_real_reverse
        (left := reference) (right := point)
        (Order.Arithmetic.sub_nonneg_direct inside.2.1)
        (Order.Arithmetic.sub_le_sub_right_direct crossing.le reference.re)
      have square := square_reversed reference.re box.xUpper
      have distance := ((vertical box.xUpper reference).trans square).trans_le
        (lower.trans_eq (Gaussian.Norm.Bounds.normSq_sub_symm reference point))
      exact False.elim (exclude ⟨box.xUpper, reference.im⟩
        ⟨⟨xOrder, Fraction.Order.Basic.le_refl _, inside.2.2.1, inside.2.2.2⟩, Or.inr (Or.inl rfl)⟩ distance)
  · by_cases bottom : box.yLower ≤ point.im
    · exact bottom
    · have crossing := Order.Arithmetic.lt_of_not_ge_direct bottom
      have lower := Gaussian.Norm.Bounds.sq_le_normSq_sub_of_imaginary_forward
        (left := reference) (right := point)
        (Order.Arithmetic.sub_nonneg_direct inside.2.2.1)
        (Order.Arithmetic.sub_le_sub_left_direct crossing.le reference.im)
      have distance := (horizontal box.yLower reference).trans_le
        (lower.trans_eq (Gaussian.Norm.Bounds.normSq_sub_symm reference point))
      exact False.elim (exclude ⟨reference.re, box.yLower⟩
        ⟨⟨inside.1, inside.2.1, Fraction.Order.Basic.le_refl _, yOrder⟩, Or.inr (Or.inr (Or.inl rfl))⟩ distance)
  · by_cases top : point.im ≤ box.yUpper
    · exact top
    · have crossing := Order.Arithmetic.lt_of_not_ge_direct top
      have lower := Gaussian.Norm.Bounds.sq_le_normSq_sub_of_imaginary_reverse
        (left := reference) (right := point)
        (Order.Arithmetic.sub_nonneg_direct inside.2.2.2)
        (Order.Arithmetic.sub_le_sub_right_direct crossing.le reference.im)
      have square := square_reversed reference.im box.yUpper
      have distance := ((horizontal box.yUpper reference).trans square).trans_le
        (lower.trans_eq (Gaussian.Norm.Bounds.normSq_sub_symm reference point))
      exact False.elim (exclude ⟨reference.re, box.yUpper⟩
        ⟨⟨inside.1, inside.2.1, yOrder, Fraction.Order.Basic.le_refl _⟩, Or.inr (Or.inr (Or.inr rfl))⟩ distance)

end BoundaryClearance

end Purelib.Polynomial.Clearance.Box.Boundary.Basic

end
