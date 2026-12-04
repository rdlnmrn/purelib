module
import Purelib.Algebra.Field.ExplicitField
public import Purelib.Geometry.Circles.Concyclic.Determinant
public import Purelib.Geometry.Circles.SubtendedSpread
public import Purelib.Geometry.Plane.Point.Quadrance
public import Purelib.Geometry.Quadrilaterals.Cyclic.Basic
public import Purelib.Geometry.Quadrilaterals.Cyclic.Spread
public import Purelib.Geometry.Trigonometry.QuadTriple.Basic
public import Purelib.Geometry.Trigonometry.Spread.Cyclic.Basic
import Purelib.Geometry.Trigonometry.Spread.Cyclic.Diagonals
public import Purelib.Geometry.Trigonometry.Spread.Quadruple
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Tactic.Ring

open Purelib.Algebra.Field (ExplicitField)

open Purelib

open Purelib.Geometry.Quadrilaterals.Basic

open Purelib.Geometry.Plane.Point

open Purelib.Geometry.Trigonometry

open Purelib.Geometry.Trigonometry.Spread

section
@[expose] public section

/-!
# Divine Proportions, Theorem 114: Ptolemy's theorem

The source proves its rational-trigonometric Ptolemy theorem by substituting
the two diagonal-spread quotients from Theorem 110 and factoring the resulting
Archimedes polynomial.  Here the same calculation is kept finite and
constructive: `ptolemy_cleared_factorization` is the denominator-cleared
polynomial identity, and `ptolemy` cancels only the two explicitly certified
nonzero denominators.
-/

section

variable {K : Type*} [ExplicitField K]

section

namespace Purelib.Geometry.Quadrilaterals.Basic.Quadrilateral

/-- Numerator of the first diagonal-spread quotient in Theorem 110. -/
def ptolemyFirstDiagonalNumerator (a b c d : K) : K :=
  (a - b) ^ 2 - (d - c) ^ 2

/-- Denominator of the first diagonal-spread quotient in Theorem 110. -/
def ptolemyFirstDiagonalDenominator (a b c d : K) : K :=
  2 * (a + b - d - c - 2 * a * b + 2 * d * c)

/-- Numerator of the second diagonal-spread quotient in Theorem 110. -/
def ptolemySecondDiagonalNumerator (a b c d : K) : K :=
  (a - d) ^ 2 - (b - c) ^ 2

/-- Denominator of the second diagonal-spread quotient in Theorem 110. -/
def ptolemySecondDiagonalDenominator (a b c d : K) : K :=
  2 * (a + d - b - c - 2 * a * d + 2 * b * c)

end Purelib.Geometry.Quadrilaterals.Basic.Quadrilateral

namespace Purelib.Geometry.Trigonometry.Spread.Cyclic.Basic.Quadrilateral.CyclicSubtendedSpreads

/-- The two denominators whose nonvanishing is the book's definition of a solvable cyclic quadrilateral. -/
def IsSolvable
    (spreads : Quadrilateral.CyclicSubtendedSpreads K) : Prop :=
  Purelib.Geometry.Quadrilaterals.Basic.Quadrilateral.ptolemyFirstDiagonalDenominator spreads.r₁₂ spreads.r₂₃
      spreads.r₃₄ spreads.r₁₄ ≠ 0 ∧
    Purelib.Geometry.Quadrilaterals.Basic.Quadrilateral.ptolemySecondDiagonalDenominator spreads.r₁₂ spreads.r₂₃
      spreads.r₃₄ spreads.r₁₄ ≠ 0

end Purelib.Geometry.Trigonometry.Spread.Cyclic.Basic.Quadrilateral.CyclicSubtendedSpreads

namespace Purelib.Geometry.Quadrilaterals.Basic.Quadrilateral

/-- The auxiliary polynomial `B` displayed in the source's computer-assisted factorization proof. -/
def ptolemyAuxiliaryFunction (a b c d : K) : K :=
  4 * (a + c - b - d) *
      ((a - c) ^ 2 * (b + d) * (b + d - 1) -
        (b - d) ^ 2 * (a + c) * (a + c - 1)) -
    Quadruple.quadrupleSpreadFunction a b c d

/-- Archimedes' polynomial after both diagonal-spread quotients have been cleared. Its third input is represented by the
product of their numerators, and the first two inputs are scaled by the product of their denominators. -/
def ptolemyClearedArchimedes (a b c d : K) : K :=
  let denominator :=
    ptolemyFirstDiagonalDenominator a b c d *
      ptolemySecondDiagonalDenominator a b c d
  let diagonalProductNumerator :=
    ptolemyFirstDiagonalNumerator a b c d *
      ptolemySecondDiagonalNumerator a b c d
  (a * c * denominator + d * b * denominator +
      diagonalProductNumerator) ^ 2 -
    2 * ((a * c * denominator) ^ 2 + (d * b * denominator) ^ 2 +
      diagonalProductNumerator ^ 2)

/-- The Ptolemy factorization in opposite-side sums and products.

The four retained scalars keep the final elimination at degree eight instead of expanding all side variables.
-/
private theorem ptolemy_factorization_symmetric
    (s t x y : K) :
    let denominator := 4 * ((s - t) * (s + t - 2 * s * t) -
      4 * x * (1 - t) ^ 2 + 4 * y * (1 - s) ^ 2)
    let numerator := (s - t) ^ 2 * (s ^ 2 - t ^ 2 - 4 * x + 4 * y)
    let core := -(s - t) ^ 2 + 4 * x * (1 - t) + 4 * y * (1 - s) + 8 * x * y
    let quadruple := core ^ 2 - 64 * x * y * (1 - s + x) * (1 - t + y)
    (x * denominator + y * denominator + numerator) ^ 2 -
      2 * ((x * denominator) ^ 2 + (y * denominator) ^ 2 + numerator ^ 2) =
      quadruple * (4 * (s - t) *
        (s * t * (t - s) - 4 * x * t * (t - 1) + 4 * y * s * (s - 1)) - quadruple) := by
  dsimp only
  ring1

/-- The denominator-cleared factorization used in the proof of Theorem 114. It is a universal polynomial identity, so it
has no solvability hypothesis. -/
theorem ptolemy_cleared_factorization (a b c d : K) :
    ptolemyClearedArchimedes a b c d =
      Quadruple.quadrupleSpreadFunction a b c d *
        ptolemyAuxiliaryFunction a b c d := by
  let s := a + c
  let t := b + d
  let x := a * c
  let y := b * d
  let denominator := 4 * ((s - t) * (s + t - 2 * s * t) -
    4 * x * (1 - t) ^ 2 + 4 * y * (1 - s) ^ 2)
  let numerator := (s - t) ^ 2 * (s ^ 2 - t ^ 2 - 4 * x + 4 * y)
  let core := -(s - t) ^ 2 + 4 * x * (1 - t) + 4 * y * (1 - s) + 8 * x * y
  let quadruple := core ^ 2 - 64 * x * y * (1 - s + x) * (1 - t + y)
  have denominatorEq :
      Quadrilateral.ptolemyFirstDiagonalDenominator a b c d *
        Quadrilateral.ptolemySecondDiagonalDenominator a b c d = denominator := by
    dsimp only [Quadrilateral.ptolemyFirstDiagonalDenominator,
      Quadrilateral.ptolemySecondDiagonalDenominator, denominator, s, t, x, y]
    ring1
  have numeratorEq :
      Quadrilateral.ptolemyFirstDiagonalNumerator a b c d *
        Quadrilateral.ptolemySecondDiagonalNumerator a b c d = numerator := by
    dsimp only [Quadrilateral.ptolemyFirstDiagonalNumerator,
      Quadrilateral.ptolemySecondDiagonalNumerator, numerator, s, t, x, y]
    ring1
  have coreEq : Quadruple.quadrupleSpreadCore a b c d = core := by
    dsimp only [Quadruple.quadrupleSpreadCore, core, s, t, x, y]
    ring1
  have complementsEq : 64 * a * b * c * d * (1 - a) * (1 - b) * (1 - c) * (1 - d) =
      64 * x * y * (1 - s + x) * (1 - t + y) := by
    dsimp only [s, t, x, y]
    ring1
  have quadrupleEq : Quadruple.quadrupleSpreadFunction a b c d = quadruple := by
    unfold Quadruple.quadrupleSpreadFunction
    rw [coreEq, complementsEq]
  have auxiliaryEq : Quadrilateral.ptolemyAuxiliaryFunction a b c d =
      4 * (s - t) *
        (s * t * (t - s) - 4 * x * t * (t - 1) + 4 * y * s * (s - 1)) - quadruple := by
    unfold Quadrilateral.ptolemyAuxiliaryFunction
    rw [quadrupleEq]
    congr 1
    dsimp only [s, t, x, y]
    ring1
  unfold ptolemyClearedArchimedes
  dsimp only
  rw [denominatorEq, numeratorEq, quadrupleEq, auxiliaryEq]
  have db : d * b = y := by dsimp only [y]; ring1
  rw [db]
  change (x * denominator + y * denominator + numerator) ^ 2 -
    2 * ((x * denominator) ^ 2 + (y * denominator) ^ 2 + numerator ^ 2) = _
  exact ptolemy_factorization_symmetric s t x y

/-- Theorem 114 (Ptolemy): for a solvable cyclic quadrilateral, the products of opposite side spreads and the product of
the diagonal spreads form a quad triple. -/
theorem ptolemy
    (spreads : Quadrilateral.CyclicSubtendedSpreads K)
    (twoNonzero : (2 : K) ≠ 0)
    (solvable : Cyclic.Basic.Quadrilateral.CyclicSubtendedSpreads.IsSolvable spreads) :
    Trigonometry.QuadTriple
      (spreads.r₁₂ * spreads.r₃₄)
      (spreads.r₁₄ * spreads.r₂₃)
      (spreads.r₁₃ * spreads.r₂₄) := by
  let a := spreads.r₁₂
  let b := spreads.r₂₃
  let c := spreads.r₃₄
  let d := spreads.r₁₄
  let firstNumerator := ptolemyFirstDiagonalNumerator a b c d
  let firstDenominator := ptolemyFirstDiagonalDenominator a b c d
  let secondNumerator := ptolemySecondDiagonalNumerator a b c d
  let secondDenominator := ptolemySecondDiagonalDenominator a b c d
  let denominator := firstDenominator * secondDenominator
  have theorem110 := Quadrilateral.cyclic_quadrilateral_spreads spreads twoNonzero
  have quadrupleRelation : Quadruple.quadrupleSpreadFunction a b c d = 0 := by
    exact theorem110.1
  have firstDenominatorNonzero : firstDenominator ≠ 0 := by
    exact solvable.1
  have secondDenominatorNonzero : secondDenominator ≠ 0 := by
    exact solvable.2
  have denominatorNonzero : denominator ≠ 0 :=
    ExplicitField.mul_ne_zero firstDenominatorNonzero
      secondDenominatorNonzero
  have firstFormula : spreads.r₁₃ = firstNumerator / firstDenominator := by
    exact theorem110.2.1 firstDenominatorNonzero
  have secondFormula : spreads.r₂₄ = secondNumerator / secondDenominator := by
    exact theorem110.2.2 secondDenominatorNonzero
  have firstCleared : spreads.r₁₃ * firstDenominator = firstNumerator := by
    rw [firstFormula]
    exact ExplicitField.div_mul_cancel firstNumerator
      firstDenominatorNonzero
  have secondCleared : spreads.r₂₄ * secondDenominator = secondNumerator := by
    rw [secondFormula]
    exact ExplicitField.div_mul_cancel secondNumerator
      secondDenominatorNonzero
  have diagonalProductCleared :
      (spreads.r₁₃ * spreads.r₂₄) * denominator =
        firstNumerator * secondNumerator := by
    unfold denominator
    calc
      (spreads.r₁₃ * spreads.r₂₄) *
          (firstDenominator * secondDenominator) =
        (spreads.r₁₃ * firstDenominator) *
          (spreads.r₂₄ * secondDenominator) := by ring1
      _ = firstNumerator * secondNumerator := by
        rw [firstCleared, secondCleared]
  unfold Trigonometry.QuadTriple
  apply ExplicitField.eq_zero_of_mul_eq_zero_left
    (ExplicitField.mul_ne_zero denominatorNonzero denominatorNonzero)
  calc
    denominator * denominator *
        QuadTriple.Basic.archimedesFunction (spreads.r₁₂ * spreads.r₃₄)
          (spreads.r₁₄ * spreads.r₂₃)
          (spreads.r₁₃ * spreads.r₂₄) =
      ((spreads.r₁₂ * spreads.r₃₄) * denominator +
          (spreads.r₁₄ * spreads.r₂₃) * denominator +
          firstNumerator * secondNumerator) ^ 2 -
        2 * (((spreads.r₁₂ * spreads.r₃₄) * denominator) ^ 2 +
          ((spreads.r₁₄ * spreads.r₂₃) * denominator) ^ 2 +
          (firstNumerator * secondNumerator) ^ 2) := by
            unfold QuadTriple.Basic.archimedesFunction
            rw [← diagonalProductCleared]
            ring1
    _ = ptolemyClearedArchimedes a b c d := by
      unfold ptolemyClearedArchimedes denominator firstNumerator
        firstDenominator secondNumerator secondDenominator a b c d
      rfl
    _ = Quadruple.quadrupleSpreadFunction a b c d *
        ptolemyAuxiliaryFunction a b c d :=
      ptolemy_cleared_factorization a b c d
    _ = 0 := by rw [quadrupleRelation]; ring1

private theorem archimedes_complex_sum (a₁ b₁ a₂ b₂ : K) :
    QuadTriple.Basic.archimedesFunction (a₁ ^ 2 + b₁ ^ 2) (a₂ ^ 2 + b₂ ^ 2)
        ((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2) =
      4 * (a₁ * b₂ - a₂ * b₁) ^ 2 := by
  unfold QuadTriple.Basic.archimedesFunction
  ring1

/-- Universal coordinate-level Ptolemy identity: Archimedes' polynomial of the three opposite-pair quadrance products is
four times the square of the four-point circle determinant.

No distinctness, noncollinearity, characteristic, or solvability hypothesis is required. -/
theorem ptolemy_archimedes_eq_four_mul_fourPointCircleDeterminant_sq
    (first second third fourth : Geometry.Plane.Point K) :
    QuadTriple.Basic.archimedesFunction
        (Quadrance.quadrance first second * Quadrance.quadrance third fourth)
        (Quadrance.quadrance first fourth * Quadrance.quadrance second third)
        (Quadrance.quadrance first third * Quadrance.quadrance second fourth) =
      4 * Curves.Plane.Conic.fourPointCircleDeterminant first second third fourth ^ 2 := by
  let u₁ := first.x - fourth.x
  let v₁ := first.y - fourth.y
  let u₂ := second.x - fourth.x
  let v₂ := second.y - fourth.y
  let u₃ := third.x - fourth.x
  let v₃ := third.y - fourth.y
  let a₁ := (u₁ - u₂) * u₃ - (v₁ - v₂) * v₃
  let b₁ := (u₁ - u₂) * v₃ + (v₁ - v₂) * u₃
  let a₂ := (u₂ - u₃) * u₁ - (v₂ - v₃) * v₁
  let b₂ := (u₂ - u₃) * v₁ + (v₂ - v₃) * u₁
  have h₁ : Quadrance.quadrance first second * Quadrance.quadrance third fourth =
      a₁ ^ 2 + b₁ ^ 2 := by
    unfold Quadrance.quadrance
    dsimp only [a₁, b₁, u₁, v₁, u₂, v₂, u₃, v₃]
    ring1
  have h₂ : Quadrance.quadrance first fourth * Quadrance.quadrance second third =
      a₂ ^ 2 + b₂ ^ 2 := by
    unfold Quadrance.quadrance
    dsimp only [a₂, b₂, u₁, v₁, u₂, v₂, u₃, v₃]
    ring1
  have h₃ : Quadrance.quadrance first third * Quadrance.quadrance second fourth =
      (a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2 := by
    unfold Quadrance.quadrance
    dsimp only [a₁, b₁, a₂, b₂, u₁, v₁, u₂, v₂, u₃, v₃]
    ring1
  have hDet : a₁ * b₂ - a₂ * b₁ =
      -Curves.Plane.Conic.fourPointCircleDeterminant first second third fourth := by
    unfold Curves.Plane.Conic.fourPointCircleDeterminant
      Quadrance.quadrance Geometry.Plane.Line.Incidence.pointDeterminant
    dsimp only [a₁, b₁, a₂, b₂, u₁, v₁, u₂, v₂, u₃, v₃]
    ring1
  rw [h₁, h₂, h₃, archimedes_complex_sum a₁ b₁ a₂ b₂, hDet]
  ring1

/-- Universal coordinate-level Ptolemy identity in terms of the printed 4×4 coordinate circle determinant. -/
theorem ptolemy_archimedes_eq_four_mul_coordinateCircleDeterminant_sq
    (first second third fourth : Geometry.Plane.Point K) :
    QuadTriple.Basic.archimedesFunction
        (Quadrance.quadrance first second * Quadrance.quadrance third fourth)
        (Quadrance.quadrance first fourth * Quadrance.quadrance second third)
        (Quadrance.quadrance first third * Quadrance.quadrance second fourth) =
      4 * coordinateCircleDeterminant first second third fourth ^ 2 := by
  rw [coordinateCircleDeterminant_eq_fourPointCircleDeterminant]
  exact ptolemy_archimedes_eq_four_mul_fourPointCircleDeterminant_sq first second third fourth

/-- Coordinate-level Ptolemy theorem on any presented circle: for any four points lying on one circle, the three
opposite-pair quadrance products form a quad triple without any solvability or characteristic restriction. -/
theorem ptolemy_quadrance_of_circle
    (circle : Curves.Plane.Conic K) (center : Geometry.Plane.Point K) (circleQuadrance : K)
    (presentation : circle.IsCirclePresentation center circleQuadrance)
    (first second third fourth : Geometry.Plane.Point K)
    (firstOnCircle : circle.Contains first)
    (secondOnCircle : circle.Contains second)
    (thirdOnCircle : circle.Contains third)
    (fourthOnCircle : circle.Contains fourth) :
    Trigonometry.QuadTriple
      (Quadrance.quadrance first second * Quadrance.quadrance third fourth)
      (Quadrance.quadrance first fourth * Quadrance.quadrance second third)
      (Quadrance.quadrance first third * Quadrance.quadrance second fourth) := by
  unfold Trigonometry.QuadTriple
  rw [ptolemy_archimedes_eq_four_mul_fourPointCircleDeterminant_sq,
    Curves.Plane.Conic.fourPointCircleDeterminant_eq_zero circle center circleQuadrance
      presentation first second third fourth firstOnCircle secondOnCircle
      thirdOnCircle fourthOnCircle]
  ring1

/-- Coordinate-level Ptolemy theorem for any cyclic quadrilateral (covering squares, rectangles, and all non-solvable
cyclic quadrilaterals). -/
theorem ptolemy_quadrance_of_isCyclic
    (quadrilateral : Quadrilaterals.Basic.Quadrilateral K)
    (cyclic : quadrilateral.IsCyclic) :
    Trigonometry.QuadTriple
      (Quadrance.quadrance quadrilateral.first quadrilateral.second *
        Quadrance.quadrance quadrilateral.third quadrilateral.fourth)
      (Quadrance.quadrance quadrilateral.first quadrilateral.fourth *
        Quadrance.quadrance quadrilateral.second quadrilateral.third)
      (Quadrance.quadrance quadrilateral.first quadrilateral.third *
        Quadrance.quadrance quadrilateral.second quadrilateral.fourth) := by
  rcases cyclic with
    ⟨circle, center, circleQuadrance, presentation, firstOnCircle,
      secondOnCircle, thirdOnCircle, fourthOnCircle⟩
  exact ptolemy_quadrance_of_circle circle center circleQuadrance presentation
    quadrilateral.first quadrilateral.second quadrilateral.third quadrilateral.fourth
    firstOnCircle secondOnCircle thirdOnCircle fourthOnCircle

/-- Coordinate-level Ptolemy characterization: when `2 ≠ 0`, the quadrance-product quad-triple relation holds if and
only if the four-point coordinate circle determinant vanishes. -/
theorem ptolemy_quadrance_iff_coordinateCircleDeterminant_eq_zero
    [DecidableEq K]
    (first second third fourth : Geometry.Plane.Point K)
    (twoNonzero : (2 : K) ≠ 0) :
    Trigonometry.QuadTriple
        (Quadrance.quadrance first second * Quadrance.quadrance third fourth)
        (Quadrance.quadrance first fourth * Quadrance.quadrance second third)
        (Quadrance.quadrance first third * Quadrance.quadrance second fourth) ↔
      coordinateCircleDeterminant first second third fourth = 0 := by
  unfold Trigonometry.QuadTriple
  rw [ptolemy_archimedes_eq_four_mul_coordinateCircleDeterminant_sq]
  have fourNonzero : (4 : K) ≠ 0 := by
    have prod := ExplicitField.mul_ne_zero twoNonzero twoNonzero
    simpa only [show (4 : K) = 2 * 2 by ring1] using prod
  constructor
  · intro hZero
    have sqZero : coordinateCircleDeterminant first second third fourth ^ 2 = 0 :=
      ExplicitField.eq_zero_of_mul_eq_zero_left fourNonzero hZero
    have mulZero : coordinateCircleDeterminant first second third fourth *
        coordinateCircleDeterminant first second third fourth = 0 := by
      simpa only [show coordinateCircleDeterminant first second third fourth ^ 2 =
        coordinateCircleDeterminant first second third fourth *
          coordinateCircleDeterminant first second third fourth by ring1] using sqZero
    by_cases hDet : coordinateCircleDeterminant first second third fourth = 0
    · exact hDet
    · exact False.elim (ExplicitField.mul_ne_zero hDet hDet mulZero)
  · intro hDet
    rw [hDet]
    ring1

/-- Normalized subtended-spread Ptolemy theorem on any presented circle, without the `IsSolvable` denominator
restriction. -/
theorem ptolemy_normalizedSubtendedSpreads_of_circle
    (circle : Curves.Plane.Conic K) (center : Geometry.Plane.Point K) (circleQuadrance : K)
    (presentation : circle.IsCirclePresentation center circleQuadrance)
    (first second third fourth : Geometry.Plane.Point K)
    (firstOnCircle : circle.Contains first)
    (secondOnCircle : circle.Contains second)
    (thirdOnCircle : circle.Contains third)
    (fourthOnCircle : circle.Contains fourth) :
    Trigonometry.QuadTriple
      (normalizedSubtendedSpread circleQuadrance first second *
        normalizedSubtendedSpread circleQuadrance third fourth)
      (normalizedSubtendedSpread circleQuadrance first fourth *
        normalizedSubtendedSpread circleQuadrance second third)
      (normalizedSubtendedSpread circleQuadrance first third *
        normalizedSubtendedSpread circleQuadrance second fourth) := by
  have quadTriple := ptolemy_quadrance_of_circle circle center circleQuadrance presentation
    first second third fourth firstOnCircle secondOnCircle thirdOnCircle fourthOnCircle
  unfold Trigonometry.QuadTriple at quadTriple ⊢
  unfold QuadTriple.Basic.archimedesFunction at quadTriple ⊢
  unfold normalizedSubtendedSpread
  simp only [ExplicitField.div_eq_mul_inv]
  have factored :
      ((Quadrance.quadrance first second * (4 * circleQuadrance)⁻¹ *
            (Quadrance.quadrance third fourth * (4 * circleQuadrance)⁻¹) +
          Quadrance.quadrance first fourth * (4 * circleQuadrance)⁻¹ *
            (Quadrance.quadrance second third * (4 * circleQuadrance)⁻¹) +
          Quadrance.quadrance first third * (4 * circleQuadrance)⁻¹ *
            (Quadrance.quadrance second fourth * (4 * circleQuadrance)⁻¹)) ^ 2 -
        2 * ((Quadrance.quadrance first second * (4 * circleQuadrance)⁻¹ *
              (Quadrance.quadrance third fourth * (4 * circleQuadrance)⁻¹)) ^ 2 +
            (Quadrance.quadrance first fourth * (4 * circleQuadrance)⁻¹ *
              (Quadrance.quadrance second third * (4 * circleQuadrance)⁻¹)) ^ 2 +
            (Quadrance.quadrance first third * (4 * circleQuadrance)⁻¹ *
              (Quadrance.quadrance second fourth * (4 * circleQuadrance)⁻¹)) ^ 2)) =
        (4 * circleQuadrance)⁻¹ ^ 4 *
          ((Quadrance.quadrance first second * Quadrance.quadrance third fourth +
            Quadrance.quadrance first fourth * Quadrance.quadrance second third +
            Quadrance.quadrance first third * Quadrance.quadrance second fourth) ^ 2 -
          2 * ((Quadrance.quadrance first second * Quadrance.quadrance third fourth) ^ 2 +
              (Quadrance.quadrance first fourth * Quadrance.quadrance second third) ^ 2 +
              (Quadrance.quadrance first third * Quadrance.quadrance second fourth) ^ 2)) := by
    ring1
  rw [factored, quadTriple]
  ring1

/-- Spread-level Ptolemy theorem for the normalized subtended spreads of any cyclic quadrilateral on a non-null circle,
without the `IsSolvable` restriction. -/
theorem ptolemy_of_normalizedCyclicSubtendedSpreads
    [Nontrivial K] [DecidableEq K]
    (quadrilateral : Quadrilaterals.Basic.Quadrilateral K)
    (circle : Curves.Plane.Conic K) (center : Geometry.Plane.Point K) (circleQuadrance : K)
    (twoNonzero : (2 : K) ≠ 0)
    (quadranceNonzero : circleQuadrance ≠ 0)
    (presentation : circle.IsCirclePresentation center circleQuadrance)
    (firstOnCircle : circle.Contains quadrilateral.first)
    (secondOnCircle : circle.Contains quadrilateral.second)
    (thirdOnCircle : circle.Contains quadrilateral.third)
    (fourthOnCircle : circle.Contains quadrilateral.fourth) :
    let spreads := normalizedCyclicSubtendedSpreads quadrilateral circle center circleQuadrance
      twoNonzero quadranceNonzero presentation firstOnCircle secondOnCircle
      thirdOnCircle fourthOnCircle
    Trigonometry.QuadTriple
      (spreads.r₁₂ * spreads.r₃₄)
      (spreads.r₁₄ * spreads.r₂₃)
      (spreads.r₁₃ * spreads.r₂₄) :=
  ptolemy_normalizedSubtendedSpreads_of_circle circle center circleQuadrance presentation
    quadrilateral.first quadrilateral.second quadrilateral.third quadrilateral.fourth
    firstOnCircle secondOnCircle thirdOnCircle fourthOnCircle

end Purelib.Geometry.Quadrilaterals.Basic.Quadrilateral

end

end

end
