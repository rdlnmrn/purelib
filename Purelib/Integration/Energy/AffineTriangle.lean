module

import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Integration.Energy.Polygon
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Mathlib.Order.Basic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Geometry.Triangles.SignedArea

section
@[expose] public section

/-!
# Triangulated finite surface energy

This module supplies the two-dimensional algebraic bridge for the second
Riemann bilinear relation.  A finite sample consists of a genuine oriented
triangulation, primitive values at its vertices, an exact identification of
its outer boundary with the displayed A/B period commutators, and a checked
lower-energy inequality on every face.  Incidence cancellation and finite
summation then derive the global surface lower theorem consumed by
`PreparedEnergy`; it is not repeated as an assumption.
-/

namespace Purelib.Integration.Energy.AffineTriangle

open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

section
open Purelib.Data.Rat
open Purelib.Topology.Polygon
/-- One quarter of the imaginary wedge area on the original oriented triangle's retained primitive values. -/
def triangleEnergy {vertexCount : Nat}
    (primitive : Fin vertexCount -> Stokes.PrimitivePoint)
    (triangle :
      Stokes.OrientedTriangle vertexCount) :
    Fraction.Rational :=
  (Stokes.triangleWedgeArea
    (primitive triangle.first) (primitive triangle.second)
      (primitive triangle.third)).im / 4

/-- One quarter of the imaginary wedge area of the three ordered primitive points. -/
def primitiveTriangleEnergy
    (first second third : Stokes.PrimitivePoint) : Fraction.Rational :=
  (Stokes.triangleWedgeArea first second third).im / 4

end

section
open Purelib.Data.Gaussian
open Purelib.Integration.Energy in
open Purelib.Topology.Polygon in
/-- Form the paired energy primitive of the exact coefficient-times-point value. -/
def affineEnergyPrimitive (coefficient point : Basic.Canonical) :
  Stokes.PrimitivePoint :=
  Polygon.energyPrimitivePoint (coefficient * point)

open Purelib.Data.Rat in
open Purelib.Integration.Energy in
open Purelib.Topology.Polygon in
/-- An affine primitive triangle has energy equal to coordinate area times the coefficient's squared norm. -/
theorem affinePrimitiveTriangleEnergy_eq
    (coefficient first second third : Basic.Canonical) :
    primitiveTriangleEnergy
        (affineEnergyPrimitive coefficient first)
        (affineEnergyPrimitive coefficient second)
        (affineEnergyPrimitive coefficient third) =
      coordinateTriangleArea first second third *
        Norm.Basic.normSq coefficient := by
  have wedgeImaginary :
      (Stokes.triangleWedgeArea
        (affineEnergyPrimitive coefficient first)
        (affineEnergyPrimitive coefficient second)
        (affineEnergyPrimitive coefficient third)).im =
      2 *
        ((second.re - first.re) * (third.im - first.im) -
          (second.im - first.im) * (third.re - first.re)) *
        Norm.Basic.normSq coefficient := by
    unfold affineEnergyPrimitive Polygon.energyPrimitivePoint
      Stokes.triangleWedgeArea
      Basic.conj
      Norm.Basic.normSq
    simp only [Basic.sub_re,
      Basic.sub_im,
      Basic.mul_re,
      Basic.mul_im]
    ring1
  unfold primitiveTriangleEnergy
  rw [wedgeImaginary]
  unfold coordinateTriangleArea
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  calc
    (2 *
          ((second.re - first.re) * (third.im - first.im) -
            (second.im - first.im) * (third.re - first.re)) *
          Norm.Basic.normSq coefficient) * 4⁻¹ =
        ((second.re - first.re) * (third.im - first.im) -
          (second.im - first.im) * (third.re - first.re)) *
          Norm.Basic.normSq coefficient *
            (2 * 4⁻¹) := by ring1
    _ = ((second.re - first.re) * (third.im - first.im) -
          (second.im - first.im) * (third.re - first.re)) *
          Norm.Basic.normSq coefficient * 2⁻¹ := by
      rw [show (2 : Fraction.Rational) * 4⁻¹ = 2⁻¹ by decide]
    _ = (((second.re - first.re) * (third.im - first.im) -
          (second.im - first.im) * (third.re - first.re)) * 2⁻¹) *
          Norm.Basic.normSq coefficient := by ring1

open Purelib.Data.Rat in
/-- Half the imaginary part of the conjugate-first-times-second Gaussian product. -/
def crossEnergy (first second : Basic.Canonical) : Fraction.Rational :=
  (Basic.conj first * second).im / 2

open Purelib.Data.Rat in
open Purelib.Integration.Energy in
open Purelib.Topology.Polygon in
/-- The energy of three paired Gaussian primitives is the cross energy of their two directed increments. -/
theorem primitiveTriangleEnergy_energyPrimitivePoint_eq_crossEnergy
    (first second third : Basic.Canonical) :
    primitiveTriangleEnergy (Polygon.energyPrimitivePoint first)
        (Polygon.energyPrimitivePoint second) (Polygon.energyPrimitivePoint third) =
      crossEnergy (second - first) (third - first) := by
  unfold primitiveTriangleEnergy Polygon.energyPrimitivePoint crossEnergy
    Stokes.triangleWedgeArea
    Basic.conj
  simp only [Basic.sub_re,
    Basic.sub_im,
    Basic.mul_im,
    Fraction.Field.div_eq_mul_inv_direct]
  rw [show (2 : Fraction.Rational)⁻¹ = 2 * (4 : Fraction.Rational)⁻¹ by decide]
  ring1

section
open Purelib.Data.Rat
open Purelib.Integration.Energy
/-- Expand cross energy under two additive errors into the original value and three separate error contributions. -/
theorem crossEnergy_add_add (first second firstError secondError :
  Basic.Canonical) :
    crossEnergy (first + firstError) (second + secondError) =
      crossEnergy first second + crossEnergy firstError second +
        crossEnergy first secondError + crossEnergy firstError secondError := by
  unfold crossEnergy Basic.conj
  simp only [Basic.add_re,
    Basic.add_im,
    Basic.mul_im,
    Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Cross energy squared is bounded by one quarter of the product of the two squared norms. -/
theorem crossEnergy_sq_le (first second : Basic.Canonical) :
    crossEnergy first second ^ 2 <=
      Norm.Basic.normSq first *
        Norm.Basic.normSq second / 4 := by
  let product := Basic.conj first * second
  have imaginarySquare : product.im ^ 2 <=
      Norm.Basic.normSq product := by
    unfold Norm.Basic.normSq
    exact le_add_of_nonneg_left
      (Fraction.Order.Arithmetic.sq_nonneg_direct product.re)
  have scaled := Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
    imaginarySquare (show (0 : Fraction.Rational) <= (4 : Fraction.Rational)⁻¹ by decide)
  dsimp only [product] at scaled
  rw [Norm.Basic.normSq_mul,
    Norm.Basic.normSq_conj] at scaled
  unfold crossEnergy
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  have halfSquare : (2 : Fraction.Rational)⁻¹ ^ 2 = (4 : Fraction.Rational)⁻¹ := by decide
  calc
    ((Basic.conj first * second).im * 2⁻¹) ^ 2 =
        (Basic.conj first * second).im ^ 2 *
          4⁻¹ := by
      rw [← halfSquare]
      ring1
    _ <= Norm.Basic.normSq first *
          Norm.Basic.normSq second * 4⁻¹ := scaled

/-- A nonnegative budget whose square bounds the quarter norm product bounds cross energy from below by its negative. -/
theorem neg_budget_le_crossEnergy (first second : Basic.Canonical)
    (budget : Fraction.Rational) (budgetNonnegative : 0 <= budget)
    (productBound :
      Norm.Basic.normSq first *
          Norm.Basic.normSq second / 4 <=
        budget ^ 2) :
    -budget <= crossEnergy first second :=
  Fraction.Order.Arithmetic.neg_le_of_sq_le_sq_direct budgetNonnegative
    ((crossEnergy_sq_le first second).trans productBound)

/-- Separate first, second and mixed nonnegative error budgets give a lower bound for perturbed cross energy.

Each original norm-product estimate remains attached to its own error term, preserving all three payments. -/
theorem crossEnergy_sub_budget_le_add_add
    (first second firstError secondError : Basic.Canonical)
    (firstBudget secondBudget mixedBudget : Fraction.Rational)
    (firstBudgetNonnegative : 0 <= firstBudget)
    (secondBudgetNonnegative : 0 <= secondBudget)
    (mixedBudgetNonnegative : 0 <= mixedBudget)
    (firstProductBound :
      Norm.Basic.normSq firstError *
          Norm.Basic.normSq second / 4 <=
        firstBudget ^ 2)
    (secondProductBound :
      Norm.Basic.normSq first *
          Norm.Basic.normSq secondError / 4 <=
        secondBudget ^ 2)
    (mixedProductBound :
      Norm.Basic.normSq firstError *
          Norm.Basic.normSq secondError / 4 <=
        mixedBudget ^ 2) :
    crossEnergy first second -
        (firstBudget + secondBudget + mixedBudget) <=
      crossEnergy (first + firstError) (second + secondError) := by
  rw [crossEnergy_add_add]
  have firstLower := neg_budget_le_crossEnergy firstError second firstBudget
    firstBudgetNonnegative firstProductBound
  have secondLower := neg_budget_le_crossEnergy first secondError secondBudget
    secondBudgetNonnegative secondProductBound
  have mixedLower := neg_budget_le_crossEnergy firstError secondError
    mixedBudget mixedBudgetNonnegative mixedProductBound
  calc
    crossEnergy first second -
          (firstBudget + secondBudget + mixedBudget) =
        crossEnergy first second + -firstBudget + -secondBudget +
          -mixedBudget := by ring1
    _ <= crossEnergy first second + crossEnergy firstError second +
          crossEnergy first secondError + crossEnergy firstError secondError :=
      add_le_add
        (add_le_add (add_le_add le_rfl firstLower) secondLower) mixedLower

end

/-- The exact coefficient-scaled finish value minus the coefficient-scaled start value. -/
def affinePrimitiveIncrement
    (coefficient start finish : Basic.Canonical) : Basic.Canonical :=
  coefficient * finish - coefficient * start

section
open Purelib.Integration.Energy
/-- The original primitive displacement minus its exact affine coordinate increment. -/
def affinePrimitiveIncrementError
    (coefficient coordinateStart coordinateFinish
      primitiveStart primitiveFinish : Basic.Canonical) : Basic.Canonical :=
  (primitiveFinish - primitiveStart) -
    affinePrimitiveIncrement coefficient coordinateStart coordinateFinish

/-- Adding the retained affine increment error reconstructs the original primitive displacement. -/
theorem affinePrimitiveIncrement_add_error
    (coefficient coordinateStart coordinateFinish
      primitiveStart primitiveFinish : Basic.Canonical) :
    affinePrimitiveIncrement coefficient coordinateStart coordinateFinish +
        affinePrimitiveIncrementError coefficient coordinateStart
          coordinateFinish primitiveStart primitiveFinish =
      primitiveFinish - primitiveStart := by
  unfold affinePrimitiveIncrementError affinePrimitiveIncrement
  apply Basic.ext <;>
    simp only [Basic.add_re,
      Basic.add_im,
      Basic.sub_re,
      Basic.sub_im,
      Basic.mul_re,
      Basic.mul_im] <;> ring1

end

open Purelib.Data.Rat in
open Purelib.Integration.Energy in
/-- The original coordinate area times coefficient norm squared, less three paid errors, bounds primitive triangle
energy.

The coordinate and primitive vertices remain separate, with distinct first, second and mixed increment-error budgets and
their norm-product certificates. -/
theorem affineTriangleEnergy_sub_budget_le
    (coefficient coordinateFirst coordinateSecond coordinateThird
      primitiveFirst primitiveSecond primitiveThird : Basic.Canonical)
    (firstBudget secondBudget mixedBudget : Fraction.Rational)
    (firstBudgetNonnegative : 0 <= firstBudget)
    (secondBudgetNonnegative : 0 <= secondBudget)
    (mixedBudgetNonnegative : 0 <= mixedBudget)
    (firstProductBound :
      Norm.Basic.normSq
            (affinePrimitiveIncrementError coefficient coordinateFirst
              coordinateSecond primitiveFirst primitiveSecond) *
          Norm.Basic.normSq
            (affinePrimitiveIncrement coefficient coordinateFirst
              coordinateThird) / 4 <= firstBudget ^ 2)
    (secondProductBound :
      Norm.Basic.normSq
            (affinePrimitiveIncrement coefficient coordinateFirst
              coordinateSecond) *
          Norm.Basic.normSq
            (affinePrimitiveIncrementError coefficient coordinateFirst
              coordinateThird primitiveFirst primitiveThird) / 4 <=
        secondBudget ^ 2)
    (mixedProductBound :
      Norm.Basic.normSq
            (affinePrimitiveIncrementError coefficient coordinateFirst
              coordinateSecond primitiveFirst primitiveSecond) *
          Norm.Basic.normSq
            (affinePrimitiveIncrementError coefficient coordinateFirst
              coordinateThird primitiveFirst primitiveThird) / 4 <=
        mixedBudget ^ 2) :
    coordinateTriangleArea coordinateFirst coordinateSecond coordinateThird *
          Norm.Basic.normSq coefficient -
        (firstBudget + secondBudget + mixedBudget) <=
      primitiveTriangleEnergy
        (Polygon.energyPrimitivePoint primitiveFirst)
        (Polygon.energyPrimitivePoint primitiveSecond)
        (Polygon.energyPrimitivePoint primitiveThird) := by
  let first := affinePrimitiveIncrement coefficient coordinateFirst
    coordinateSecond
  let second := affinePrimitiveIncrement coefficient coordinateFirst
    coordinateThird
  let firstError := affinePrimitiveIncrementError coefficient coordinateFirst
    coordinateSecond primitiveFirst primitiveSecond
  let secondError := affinePrimitiveIncrementError coefficient coordinateFirst
    coordinateThird primitiveFirst primitiveThird
  have referenceEnergy :
      crossEnergy first second =
        coordinateTriangleArea coordinateFirst coordinateSecond coordinateThird *
          Norm.Basic.normSq coefficient := by
    calc
      crossEnergy first second =
          primitiveTriangleEnergy
            (Polygon.energyPrimitivePoint (coefficient * coordinateFirst))
            (Polygon.energyPrimitivePoint (coefficient * coordinateSecond))
            (Polygon.energyPrimitivePoint (coefficient * coordinateThird)) := by
        rw [primitiveTriangleEnergy_energyPrimitivePoint_eq_crossEnergy]
        rfl
      _ = coordinateTriangleArea coordinateFirst coordinateSecond
            coordinateThird *
          Norm.Basic.normSq coefficient :=
        affinePrimitiveTriangleEnergy_eq coefficient coordinateFirst
          coordinateSecond coordinateThird
  have stable := crossEnergy_sub_budget_le_add_add first second firstError
    secondError firstBudget secondBudget mixedBudget firstBudgetNonnegative
    secondBudgetNonnegative mixedBudgetNonnegative firstProductBound
    secondProductBound mixedProductBound
  calc
    coordinateTriangleArea coordinateFirst coordinateSecond coordinateThird *
            Norm.Basic.normSq coefficient -
          (firstBudget + secondBudget + mixedBudget) =
        crossEnergy first second -
          (firstBudget + secondBudget + mixedBudget) := by rw [referenceEnergy]
    _ <= crossEnergy (first + firstError) (second + secondError) := stable
    _ = crossEnergy (primitiveSecond - primitiveFirst)
          (primitiveThird - primitiveFirst) := by
      rw [affinePrimitiveIncrement_add_error coefficient coordinateFirst
          coordinateSecond primitiveFirst primitiveSecond,
        affinePrimitiveIncrement_add_error coefficient coordinateFirst
          coordinateThird primitiveFirst primitiveThird]
    _ = primitiveTriangleEnergy
          (Polygon.energyPrimitivePoint primitiveFirst)
          (Polygon.energyPrimitivePoint primitiveSecond)
          (Polygon.energyPrimitivePoint primitiveThird) :=
      (primitiveTriangleEnergy_energyPrimitivePoint_eq_crossEnergy
        primitiveFirst primitiveSecond primitiveThird).symm

end

open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
set_option genInjectivity false in
/-- One nonnegative rational allowance bounding one quarter of a squared-norm product. -/
structure ProductBudget (left right : Basic.Canonical) where
  /-- The retained nonnegative error allowance. -/
  budget : Fraction.Rational
  /-- The retained error allowance is nonnegative. -/
  nonnegative : 0 <= budget
  /-- One quarter of the two increments' squared-norm product is bounded by the allowance squared. -/
  productBound : Norm.Basic.normSq left * Norm.Basic.normSq right / 4 <= budget ^ 2

open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Integration.Energy in
set_option genInjectivity false in
/-- Three nonnegative budgets certifying affine primitive-triangle increment errors.

The exact coefficient and both ordered triples of coordinate and primitive vertices are indexed; each retained budget
pays its corresponding first, second or mixed norm product. -/
structure AffineTriangleErrorCertificate
    (coefficient coordinateFirst coordinateSecond coordinateThird
      primitiveFirst primitiveSecond primitiveThird : Basic.Canonical) where
  /-- The retained budget certificate for the first increment error against the second affine increment. -/
  first :
    ProductBudget
      (affinePrimitiveIncrementError coefficient coordinateFirst
        coordinateSecond primitiveFirst primitiveSecond)
      (affinePrimitiveIncrement coefficient coordinateFirst
        coordinateThird)
  /-- The retained budget certificate for the first affine increment against the second increment error. -/
  second :
    ProductBudget
      (affinePrimitiveIncrement coefficient coordinateFirst
        coordinateSecond)
      (affinePrimitiveIncrementError coefficient coordinateFirst
        coordinateThird primitiveFirst primitiveThird)
  /-- The retained budget certificate for the interaction of both increment errors. -/
  mixed :
    ProductBudget
      (affinePrimitiveIncrementError coefficient coordinateFirst
        coordinateSecond primitiveFirst primitiveSecond)
      (affinePrimitiveIncrementError coefficient coordinateFirst
        coordinateThird primitiveFirst primitiveThird)

constructive_injectivity AffineTriangleErrorCertificate

namespace AffineTriangleErrorCertificate

open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Integration.Energy

/-- The retained allowance for the first increment error against the second affine increment. -/
abbrev firstBudget
    {coefficient coordinateFirst coordinateSecond coordinateThird
      primitiveFirst primitiveSecond primitiveThird : Basic.Canonical}
    (certificate : AffineTriangleErrorCertificate coefficient coordinateFirst
      coordinateSecond coordinateThird primitiveFirst primitiveSecond
      primitiveThird) : Fraction.Rational :=
  certificate.first.budget

/-- The retained allowance for the first affine increment against the second increment error. -/
abbrev secondBudget
    {coefficient coordinateFirst coordinateSecond coordinateThird
      primitiveFirst primitiveSecond primitiveThird : Basic.Canonical}
    (certificate : AffineTriangleErrorCertificate coefficient coordinateFirst
      coordinateSecond coordinateThird primitiveFirst primitiveSecond
      primitiveThird) : Fraction.Rational :=
  certificate.second.budget

/-- The retained allowance for the interaction of both increment errors. -/
abbrev mixedBudget
    {coefficient coordinateFirst coordinateSecond coordinateThird
      primitiveFirst primitiveSecond primitiveThird : Basic.Canonical}
    (certificate : AffineTriangleErrorCertificate coefficient coordinateFirst
      coordinateSecond coordinateThird primitiveFirst primitiveSecond
      primitiveThird) : Fraction.Rational :=
  certificate.mixed.budget

/-- The first retained error allowance is nonnegative. -/
theorem firstBudget_nonnegative
    {coefficient coordinateFirst coordinateSecond coordinateThird
      primitiveFirst primitiveSecond primitiveThird : Basic.Canonical}
    (certificate : AffineTriangleErrorCertificate coefficient coordinateFirst
      coordinateSecond coordinateThird primitiveFirst primitiveSecond
      primitiveThird) : 0 <= certificate.firstBudget :=
  certificate.first.nonnegative

/-- The second retained error allowance is nonnegative. -/
theorem secondBudget_nonnegative
    {coefficient coordinateFirst coordinateSecond coordinateThird
      primitiveFirst primitiveSecond primitiveThird : Basic.Canonical}
    (certificate : AffineTriangleErrorCertificate coefficient coordinateFirst
      coordinateSecond coordinateThird primitiveFirst primitiveSecond
      primitiveThird) : 0 <= certificate.secondBudget :=
  certificate.second.nonnegative

/-- The retained mixed-error allowance is nonnegative. -/
theorem mixedBudget_nonnegative
    {coefficient coordinateFirst coordinateSecond coordinateThird
      primitiveFirst primitiveSecond primitiveThird : Basic.Canonical}
    (certificate : AffineTriangleErrorCertificate coefficient coordinateFirst
      coordinateSecond coordinateThird primitiveFirst primitiveSecond
      primitiveThird) : 0 <= certificate.mixedBudget :=
  certificate.mixed.nonnegative

/-- The first error and second affine increment's quarter norm product is bounded by the first allowance squared. -/
theorem firstProductBound
    {coefficient coordinateFirst coordinateSecond coordinateThird
      primitiveFirst primitiveSecond primitiveThird : Basic.Canonical}
    (certificate : AffineTriangleErrorCertificate coefficient coordinateFirst
      coordinateSecond coordinateThird primitiveFirst primitiveSecond
      primitiveThird) :
    Norm.Basic.normSq
          (affinePrimitiveIncrementError coefficient coordinateFirst
            coordinateSecond primitiveFirst primitiveSecond) *
        Norm.Basic.normSq
          (affinePrimitiveIncrement coefficient coordinateFirst
            coordinateThird) / 4 <= certificate.firstBudget ^ 2 :=
  certificate.first.productBound

/-- The first affine increment and second error's quarter norm product is bounded by the second allowance squared. -/
theorem secondProductBound
    {coefficient coordinateFirst coordinateSecond coordinateThird
      primitiveFirst primitiveSecond primitiveThird : Basic.Canonical}
    (certificate : AffineTriangleErrorCertificate coefficient coordinateFirst
      coordinateSecond coordinateThird primitiveFirst primitiveSecond
      primitiveThird) :
    Norm.Basic.normSq
          (affinePrimitiveIncrement coefficient coordinateFirst
            coordinateSecond) *
        Norm.Basic.normSq
          (affinePrimitiveIncrementError coefficient coordinateFirst
            coordinateThird primitiveFirst primitiveThird) / 4 <=
      certificate.secondBudget ^ 2 :=
  certificate.second.productBound

/-- The two errors' quarter norm product is bounded by the mixed allowance squared. -/
theorem mixedProductBound
    {coefficient coordinateFirst coordinateSecond coordinateThird
      primitiveFirst primitiveSecond primitiveThird : Basic.Canonical}
    (certificate : AffineTriangleErrorCertificate coefficient coordinateFirst
      coordinateSecond coordinateThird primitiveFirst primitiveSecond
      primitiveThird) :
    Norm.Basic.normSq
          (affinePrimitiveIncrementError coefficient coordinateFirst
            coordinateSecond primitiveFirst primitiveSecond) *
        Norm.Basic.normSq
          (affinePrimitiveIncrementError coefficient coordinateFirst
            coordinateThird primitiveFirst primitiveThird) / 4 <=
      certificate.mixedBudget ^ 2 :=
  certificate.mixed.productBound

/-- Sum the retained first, second and mixed affine-triangle error budgets. -/
def totalBudget
    {coefficient coordinateFirst coordinateSecond coordinateThird
      primitiveFirst primitiveSecond primitiveThird : Basic.Canonical}
    (certificate : AffineTriangleErrorCertificate coefficient coordinateFirst
      coordinateSecond coordinateThird primitiveFirst primitiveSecond
      primitiveThird) : Fraction.Rational :=
  certificate.first.budget + certificate.second.budget + certificate.mixed.budget

/-- The retained total affine-triangle error budget is nonnegative. -/
theorem totalBudget_nonnegative
    {coefficient coordinateFirst coordinateSecond coordinateThird
      primitiveFirst primitiveSecond primitiveThird : Basic.Canonical}
    (certificate : AffineTriangleErrorCertificate coefficient coordinateFirst
      coordinateSecond coordinateThird primitiveFirst primitiveSecond
      primitiveThird) :
    0 <= certificate.totalBudget :=
  add_nonneg
    (add_nonneg certificate.firstBudget_nonnegative
      certificate.secondBudget_nonnegative)
    certificate.mixedBudget_nonnegative

/-- The retained certificate bounds primitive triangle energy below by affine coordinate energy less its exact total
budget. -/
theorem affineEnergy_sub_totalBudget_le
    {coefficient coordinateFirst coordinateSecond coordinateThird
      primitiveFirst primitiveSecond primitiveThird : Basic.Canonical}
    (certificate : AffineTriangleErrorCertificate coefficient coordinateFirst
      coordinateSecond coordinateThird primitiveFirst primitiveSecond
      primitiveThird) :
    coordinateTriangleArea coordinateFirst coordinateSecond coordinateThird *
          Norm.Basic.normSq coefficient -
        certificate.totalBudget <=
      primitiveTriangleEnergy
        (Polygon.energyPrimitivePoint primitiveFirst)
        (Polygon.energyPrimitivePoint primitiveSecond)
        (Polygon.energyPrimitivePoint primitiveThird) :=
  affineTriangleEnergy_sub_budget_le coefficient coordinateFirst
    coordinateSecond coordinateThird primitiveFirst primitiveSecond
    primitiveThird certificate.firstBudget certificate.secondBudget
    certificate.mixedBudget certificate.firstBudget_nonnegative
    certificate.secondBudget_nonnegative certificate.mixedBudget_nonnegative
    certificate.firstProductBound certificate.secondProductBound
    certificate.mixedProductBound

end AffineTriangleErrorCertificate

open Purelib.Data.Gaussian
open Purelib.Integration.Energy
open Purelib.Topology.Polygon
/-- The triangle from zero through the first primitive to their sum has the directed primitive cross-product energy. -/
theorem primitiveTriangleEnergy_zero_left_add
    (left right : Stokes.PrimitivePoint) :
    primitiveTriangleEnergy
        Stokes.PrimitivePoint.zero left
          (left.add right) =
      (left.left * right.right - right.left * left.right).im / 4 := by
  unfold primitiveTriangleEnergy
    Stokes.triangleWedgeArea
    Stokes.PrimitivePoint.zero
    Stokes.PrimitivePoint.add
  dsimp only
  apply congrArg (fun value : Basic.Canonical => value.im / 4)
  ring1

/-- The triangle from zero through the primitive sum to the second primitive has the same directed cross-product energy.
-/
theorem primitiveTriangleEnergy_zero_add_right
    (left right : Stokes.PrimitivePoint) :
    primitiveTriangleEnergy
        Stokes.PrimitivePoint.zero
          (left.add right) right =
      (left.left * right.right - right.left * left.right).im / 4 := by
  unfold primitiveTriangleEnergy
    Stokes.triangleWedgeArea
    Stokes.PrimitivePoint.zero
    Stokes.PrimitivePoint.add
  dsimp only
  apply congrArg (fun value : Basic.Canonical => value.im / 4)
  ring1

end Purelib.Integration.Energy.AffineTriangle

end

public section

namespace Purelib.Integration.Energy.AffineTriangle

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

/-- Cycling the actual ordered coordinate vertices preserves the original signed triangle area. -/
theorem coordinateTriangleArea_cyclic (first second third : Canonical) :
    coordinateTriangleArea second third first = coordinateTriangleArea first second third := by
  dsimp only [coordinateTriangleArea]
  apply congrArg (fun value : Rational => value / 2)
  ring1

/-- Positive original area gives a positive exact doubled coordinate numerator. -/
private theorem area_numerator_pos (first second third : Canonical)
    (positive : 0 < coordinateTriangleArea first second third) :
    0 < (second.re - first.re) * (third.im - first.im) -
      (second.im - first.im) * (third.re - first.re) := by
  have twice := Arithmetic.mul_pos_direct positive (by decide : (0 : Rational) < 2)
  change 0 < (((second.re - first.re) * (third.im - first.im) -
    (second.im - first.im) * (third.re - first.re)) / 2) * 2 at twice
  have restored := Fraction.Field.div_mul_cancel_of_ne
    ((second.re - first.re) * (third.im - first.im) - (second.im - first.im) * (third.re - first.re))
    2 (by decide : (2 : Rational) ≠ 0)
  exact restored ▸ twice

/-- An edge on a lower supporting horizontal line points right in a positively oriented triangle.

Both actual edge endpoints lie on the supplied line. The retained third
vertex lies weakly above it; positive signed area forces a strictly
positive horizontal edge displacement.
-/
theorem lower_edge_rightward (first second third : Canonical) (height : Rational)
    (positive : 0 < coordinateTriangleArea first second third)
    (firstHeight : first.im = height) (secondHeight : second.im = height)
    (above : height ≤ third.im) : first.re < second.re := by
  have positiveCross := area_numerator_pos first second third positive
  have same : (second.re - first.re) * (third.im - first.im) -
      (second.im - first.im) * (third.re - first.re) = (third.im - height) * (second.re - first.re) := by
    rewrite [firstHeight, secondHeight]
    ring1
  have product := same ▸ positiveCross
  exact Arithmetic.lt_of_sub_pos_direct
    (Arithmetic.pos_of_mul_pos_right_direct product (Arithmetic.sub_nonneg_direct above))

/-- An edge on a right supporting vertical line points up in a positively oriented triangle. -/
theorem right_edge_upward (first second third : Canonical) (abscissa : Rational)
    (positive : 0 < coordinateTriangleArea first second third)
    (firstAbscissa : first.re = abscissa) (secondAbscissa : second.re = abscissa)
    (left : third.re ≤ abscissa) : first.im < second.im := by
  have positiveCross := area_numerator_pos first second third positive
  have same : (second.re - first.re) * (third.im - first.im) -
      (second.im - first.im) * (third.re - first.re) = (abscissa - third.re) * (second.im - first.im) := by
    rewrite [firstAbscissa, secondAbscissa]
    ring1
  have product := same ▸ positiveCross
  exact Arithmetic.lt_of_sub_pos_direct
    (Arithmetic.pos_of_mul_pos_right_direct product (Arithmetic.sub_nonneg_direct left))

/-- An edge on an upper supporting horizontal line points left in a positively oriented triangle. -/
theorem upper_edge_leftward (first second third : Canonical) (height : Rational)
    (positive : 0 < coordinateTriangleArea first second third)
    (firstHeight : first.im = height) (secondHeight : second.im = height)
    (below : third.im ≤ height) : second.re < first.re := by
  have positiveCross := area_numerator_pos first second third positive
  have same : (second.re - first.re) * (third.im - first.im) -
      (second.im - first.im) * (third.re - first.re) = (height - third.im) * (first.re - second.re) := by
    rewrite [firstHeight, secondHeight]
    ring1
  have product := same ▸ positiveCross
  exact Arithmetic.lt_of_sub_pos_direct
    (Arithmetic.pos_of_mul_pos_right_direct product (Arithmetic.sub_nonneg_direct below))

/-- An edge on a left supporting vertical line points down in a positively oriented triangle. -/
theorem left_edge_downward (first second third : Canonical) (abscissa : Rational)
    (positive : 0 < coordinateTriangleArea first second third)
    (firstAbscissa : first.re = abscissa) (secondAbscissa : second.re = abscissa)
    (right : abscissa ≤ third.re) : second.im < first.im := by
  have positiveCross := area_numerator_pos first second third positive
  have same : (second.re - first.re) * (third.im - first.im) -
      (second.im - first.im) * (third.re - first.re) = (third.re - abscissa) * (first.im - second.im) := by
    rewrite [firstAbscissa, secondAbscissa]
    ring1
  have product := same ▸ positiveCross
  exact Arithmetic.lt_of_sub_pos_direct
    (Arithmetic.pos_of_mul_pos_right_direct product (Arithmetic.sub_nonneg_direct right))

/-- A nonzero coordinate triangle area requires three pairwise distinct original coordinate points. -/
public theorem coordinateTriangleArea_distinct (first second third : Canonical)
    (nonzero : coordinateTriangleArea first second third ≠ 0) :
    first ≠ second ∧ second ≠ third ∧ third ≠ first :=
  Geometry.Triangles.SignedArea.coordinateTriangleArea_distinct first second third nonzero

end Purelib.Integration.Energy.AffineTriangle

end
