module

import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Period
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Logarithm.Chart.Product
import Purelib.Approximation.Gaussian.Logarithm.Chart.Primitive
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Exact
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Correction
import Purelib.Data.Rat.Fraction.Literal
import Purelib.Tactic.Ring

/-!
# Actual zero-correction product source programs

Three original near-unit inputs retain independent chart guards and actual
primitive integration programs. Whole-process bounds derive the product
alignment; source FTC then compares their genuine program outputs. The
finite depth-zero integrals are deliberately unequal, so their operational
agreement is not a stagewise polynomial identity or an assigned value.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.Product

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Literal (rationalLiteral)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Chart
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed Cell)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Path.Primitive (PrimitivePath)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.Canonical

/-- Retain the original first nontrivial positive input. -/
private def leftPoint : Canonical := ⟨rationalLiteral 33 32 (by decide), 0⟩

/-- Retain the distinct original second positive input. -/
private def rightPoint : Canonical := ⟨rationalLiteral 65 64 (by decide), 0⟩

/-- Compute the original Gaussian product once. -/
private def productPoint := leftPoint * rightPoint

/-- The actual retained product has its exact independent coordinate reading. -/
theorem original_product : productPoint = (⟨rationalLiteral 2145 2048 (by decide), 0⟩ : Canonical) := by decide

/-- Adopt exact input bounds in the original chart constructor with a supplied positive guard. -/
private def chart (point : Canonical) (lower : Rational) (positive : 0 < lower)
    (denominator : lower ≤ normSq (point + 1))
    (reduced : normSq ((point - 1) / (point + 1)) ≤ 1 / 9) : Logarithm.Chart (Named.exact point) :=
  Logarithm.Chart.ofBounds (Named.exact point) 1 lower positive
    (by
      intro state candidate possible
      change candidate = point at possible
      rw [possible, Data.Gaussian.Basic.one_mul]
      exact denominator)
    (by
      intro numerator denominator numeratorPossible denominatorPossible
      change numerator = point at numeratorPossible
      change denominator = point at denominatorPossible
      rw [numeratorPossible, denominatorPossible, Data.Gaussian.Basic.one_mul]
      exact reduced)
    (Named.exact 0)

/-- Retain the first chart with its own lower-one denominator guard. -/
private def leftChart := chart leftPoint 1 (by decide) (by decide) (by decide)

/-- Retain the second chart with its distinct lower-two guard. -/
private def rightChart := chart rightPoint 2 (by decide) (by decide) (by decide)

/-- Retain the actual product chart with its distinct lower-three guard. -/
private def productChart := chart productPoint 3 (by decide) (by decide) (by decide)

/-- Adopt the original first chart cache in its original anchored parent. -/
private def left := Anchor.Unit.ofChart (CoherentNamed.Coherence.exact leftPoint) leftChart rfl rfl

/-- Adopt the original second chart cache in its original anchored parent. -/
private def right := Anchor.Unit.ofChart (CoherentNamed.Coherence.exact rightPoint) rightChart rfl rfl

/-- Adopt the original actual-product chart without replacing its guard or input. -/
private def product := Anchor.Unit.ofChart (CoherentNamed.Coherence.exact productPoint) productChart rfl rfl

/-- All three original input charts and guards survive anchoring literally. -/
theorem original_chart_caches : left.chart = leftChart ∧ right.chart = rightChart ∧ product.chart = productChart ∧
    left.chart.denominatorApart.lowerSq = 1 ∧ right.chart.denominatorApart.lowerSq = 2 ∧
      product.chart.denominatorApart.lowerSq = 3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Retain the original individual output region. -/
private def componentCell : Cell := ⟨0, rationalLiteral 1 64 (by decide), by decide, by decide⟩

/-- Retain the small original region containing both the actual sum and product outputs. -/
private def cell : Cell := ⟨0, 1 / 16, by decide, by decide⟩

/-- Bound every original reduced reading by the same original exact input quotient. -/
private theorem reduced_bound (point : Canonical)
    (original : Anchored.AnchoredChart (CoherentNamed.Coherence.exact point))
    (factor : original.chart.factor = 1) (bound : Rational)
    (reading : normSq ((point - 1) / (point + 1)) ≤ bound) {candidate : Canonical}
    (possible : (Reduction.reduced (Named.exact point)
      original.chart.factor original.chart.denominatorApart).process.Possible
      (Reduction.reduced (Named.exact point) original.chart.factor original.chart.denominatorApart).state candidate) :
    normSq candidate ≤ bound := by
  rcases Reduction.reduced_possible (Named.exact point) original.chart.factor
    original.chart.denominatorApart possible with
    ⟨numerator, denominator, numeratorPossible, denominatorPossible, valueEq⟩
  change numerator = point at numeratorPossible
  change denominator = point at denominatorPossible
  rw [valueEq, numeratorPossible, denominatorPossible, factor, Data.Gaussian.Basic.one_mul]
  exact reading

/-- Actual first-chart source candidates lie in the retained individual region. -/
private theorem leftMember : Cell.CellMember componentCell left.output :=
  left.output_member componentCell (rationalLiteral 1 4096 (by decide)) 0
    (reduced_bound leftPoint left rfl _ (by decide))
    (by intro candidate possible; change candidate = 0 at possible; rw [possible]; decide)
    (by decide)

/-- Actual second-chart source candidates lie in the same individual region. -/
private theorem rightMember : Cell.CellMember componentCell right.output :=
  right.output_member componentCell (rationalLiteral 1 4096 (by decide)) 0
    (reduced_bound rightPoint right rfl _ (by decide))
    (by intro candidate possible; change candidate = 0 at possible; rw [possible]; decide)
    (by decide)

/-- The actual sum process is bounded using both original possible-reading witnesses. -/
theorem original_sum_membership : Cell.CellMember cell (CoherentNamed.add left.output right.output) :=
  leftMember.add rightMember cell (by decide) (by decide)

/-- Every actual original product-chart reading lies in the retained common small region. -/
theorem original_product_membership : Cell.CellMember cell product.output :=
  product.output_member cell (rationalLiteral 1 1024 (by decide)) 0
    (reduced_bound productPoint product rfl _ (by decide))
    (by intro candidate possible; change candidate = 0 at possible; rw [possible]; decide)
    (by decide)

/-- Actual CCL multiplication agrees with the exact original supplied product input. -/
private def productEquivalent :=
  (Name.Coherent.Arithmetic.Product.Exact.exactMul_named_equivalent leftPoint rightPoint).symm

/-- Derive product alignment from actual input multiplication and whole-output bounds. -/
private def alignment := Chart.Product.ProductAlignment.ofCell
  (CoherentNamed.Coherence.exact leftPoint) (CoherentNamed.Coherence.exact rightPoint)
  (CoherentNamed.Coherence.exact productPoint) left right product productEquivalent cell (by decide)
  original_sum_membership original_product_membership

/-- The original product output agrees with the two original logarithm outputs by finite local separation. -/
def original_product_output : Equivalence.NamedEquivalent product.output.name
    (CoherentNamed.add left.output right.output).name :=
  Chart.Product.logarithm_product_of_alignment _ _ _ left right product alignment

/-- The actual original product discrepancy is derived to be zero by the constructed alignment. -/
def original_product_discrepancy : Equivalence.NamedEquivalent
    (Transition.productBranchDiscrepancy (CoherentNamed.Coherence.exact leftPoint)
      (CoherentNamed.Coherence.exact rightPoint) (CoherentNamed.Coherence.exact productPoint) left right product).name
    (Named.exact 0) := alignment.zeroDiscrepancy

/-- Retain the actual original unit seed for all three independent source integration paths. -/
private def seed := Anchor.Unit.exactOneAnchor

/-- Cache the original seed coordinate once, including its retained chart and guards. -/
private def seedReduced := Exact.Reconstruction.exactReducedValue 1 seed.chart

/-- Cache the original first reduced endpoint outside its stage producer. -/
private def leftReduced := Exact.Reconstruction.exactReducedValue leftPoint left.chart

/-- Cache the original second reduced endpoint outside its stage producer. -/
private def rightReduced := Exact.Reconstruction.exactReducedValue rightPoint right.chart

/-- Cache the original actual-product endpoint outside its stage producer. -/
private def productReduced := Exact.Reconstruction.exactReducedValue productPoint product.chart

/-- All reduced endpoint caches adopt the exact original chart readings literally. -/
theorem original_reduced_caches : seedReduced = Exact.Reconstruction.exactReducedValue 1 seed.chart ∧
    leftReduced = Exact.Reconstruction.exactReducedValue leftPoint left.chart ∧
    rightReduced = Exact.Reconstruction.exactReducedValue rightPoint right.chart ∧
    productReduced = Exact.Reconstruction.exactReducedValue productPoint product.chart := ⟨rfl, rfl, rfl, rfl⟩

/-- Cache the complete original first coordinate once, outside its source-stage producer. -/
private def leftCoordinate := Spatial.Coordinate.build seedReduced leftReduced

/-- Cache the complete original second coordinate independently. -/
private def rightCoordinate := Spatial.Coordinate.build seedReduced rightReduced

/-- Cache the complete original product coordinate independently. -/
private def productCoordinate := Spatial.Coordinate.build seedReduced productReduced

/-- Every first source stage consumes the same retained original coordinate. -/
private def leftStages (depth : Nat) :=
  Local.Primitive.Stage.build (start := seedReduced) (finish := leftReduced) leftCoordinate depth

/-- Every second source stage consumes its same separately retained coordinate. -/
private def rightStages (depth : Nat) :=
  Local.Primitive.Stage.build (start := seedReduced) (finish := rightReduced) rightCoordinate depth

/-- Every product source stage consumes the original product coordinate cache. -/
private def productStages (depth : Nat) :=
  Local.Primitive.Stage.build (start := seedReduced) (finish := productReduced) productCoordinate depth

/-- Retain the first actual source integration edge with its original program. -/
private def leftEdge := Primitive.edge 1 leftPoint seed left leftCoordinate leftStages
  (Equivalence.NamedEquivalent.refl _)

/-- Retain the second actual source integration edge with its independently supplied program. -/
private def rightEdge := Primitive.edge 1 rightPoint seed right rightCoordinate rightStages
  (Equivalence.NamedEquivalent.refl _)

/-- Retain the genuine actual-product source edge and its independent derivative cache. -/
private def productEdge := Primitive.edge 1 productPoint seed product
  productCoordinate productStages (Equivalence.NamedEquivalent.refl _)

/-- All three original edge programs adopt the same supplied source-stage and coordinate caches. -/
theorem original_program_caches :
    leftEdge.program = Local.Primitive.program leftStages
      (Exact.Reconstruction.exactReducedValue_disk 1 seed.chart)
      (Exact.Reconstruction.exactReducedValue_disk leftPoint left.chart) ∧
    rightEdge.program = Local.Primitive.program rightStages
      (Exact.Reconstruction.exactReducedValue_disk 1 seed.chart)
      (Exact.Reconstruction.exactReducedValue_disk rightPoint right.chart) ∧
    productEdge.program = Local.Primitive.program productStages
      (Exact.Reconstruction.exactReducedValue_disk 1 seed.chart)
      (Exact.Reconstruction.exactReducedValue_disk productPoint product.chart) :=
  ⟨Primitive.edge_program _ _ _ _ _ _ _, Primitive.edge_program _ _ _ _ _ _ _,
    Primitive.edge_program _ _ _ _ _ _ _⟩

/-- Keep the original first edge and original endpoint in its actual primitive path. -/
private def leftPath := PrimitivePath.cons leftEdge (.nil left.output)

/-- Keep the original second edge and original endpoint in its actual primitive path. -/
private def rightPath := PrimitivePath.cons rightEdge (.nil right.output)

/-- Keep the original product edge and original endpoint in its independently constructed path. -/
private def productPath := PrimitivePath.cons productEdge (.nil product.output)

/-- The original seed is zero by its actual reduced Horner samples and unchanged correction. -/
private def seedZero : Equivalence.NamedEquivalent seed.output.name (CoherentNamed.Coherence.exact 0).name :=
  (Arithmetic.Add.coherentAdd_zero_right _).trans (Primitive.localOutput_zero 1 seed.chart (by decide))

/-- Actual source FTC and derived product alignment compare the three retained source-program outputs. -/
def original_product_source : Equivalence.NamedEquivalent productPath.integralSum.name
    (CoherentNamed.add leftPath.integralSum rightPath.integralSum).name :=
  PrimitivePath.integralSum_eq_add leftPath rightPath productPath
    ((Arithmetic.Add.coherentAdd_zero_right seed.output).symm.trans
      (Congruence.coherentAdd_respects seed.output seed.output (CoherentNamed.Coherence.exact 0) seed.output
        (Equivalence.NamedEquivalent.refl _) seedZero.symm)) original_product_output

/-- Each actual source path retains its own original program occurrence exactly once. -/
theorem original_programs : leftPath.programs = [leftEdge.program] ∧ rightPath.programs = [rightEdge.program] ∧
    productPath.programs = [productEdge.program] := ⟨rfl, rfl, rfl⟩

/-- The genuine original reduced endpoint caches have their exact independent rational coordinates. -/
private theorem reduced_values :
    Exact.Reconstruction.exactReducedValue 1 seed.chart = 0 ∧
    Exact.Reconstruction.exactReducedValue leftPoint left.chart = (⟨rationalLiteral 1 65 (by decide), 0⟩ : Canonical) ∧
    Exact.Reconstruction.exactReducedValue rightPoint right.chart =
      (⟨rationalLiteral 1 129 (by decide), 0⟩ : Canonical) ∧
    Exact.Reconstruction.exactReducedValue productPoint product.chart =
      (⟨rationalLiteral 97 4193 (by decide), 0⟩ : Canonical) := by
  constructor
  · decide
  constructor
  · decide
  constructor <;> decide

/-- The original depth-zero integrals come from actual coefficient differentiation and integration. -/
theorem original_first_integrals :
    (leftStages 0).pullback.model.integralSample = (⟨rationalLiteral 2 65 (by decide), 0⟩ : Canonical) ∧
    (rightStages 0).pullback.model.integralSample = (⟨rationalLiteral 2 129 (by decide), 0⟩ : Canonical) ∧
    (productStages 0).pullback.model.integralSample =
      (⟨rationalLiteral 194 4193 (by decide), 0⟩ : Canonical) := by
  constructor
  · rw [Local.Primitive.Stage.integralSample, original_reduced_caches.1, original_reduced_caches.2.1,
      reduced_values.1, reduced_values.2.1]
    decide
  constructor
  · rw [Local.Primitive.Stage.integralSample, original_reduced_caches.1, original_reduced_caches.2.2.1,
      reduced_values.1, reduced_values.2.2.1]
    decide
  · rw [Local.Primitive.Stage.integralSample, original_reduced_caches.1, original_reduced_caches.2.2.2,
      reduced_values.1, reduced_values.2.2.2]
    decide

/-- Operational product agreement does not assign equal finite truncation integrals. -/
theorem original_finite_integrals_differ :
    (productStages 0).pullback.model.integralSample ≠
      (leftStages 0).pullback.model.integralSample + (rightStages 0).pullback.model.integralSample := by
  rw [original_first_integrals.1, original_first_integrals.2.1, original_first_integrals.2.2]
  decide

/-- Normalize the actual original first input coordinates in their original quadratic parameter. -/
private def leftDirection : Direction 1 := Direction.ofPair ⟨leftPoint.re, leftPoint.im⟩ (by decide)

/-- Normalize the actual original second input coordinates without selecting a branch integer. -/
private def rightDirection : Direction 1 := Direction.ofPair ⟨rightPoint.re, rightPoint.im⟩ (by decide)

/-- Normalize the actual original product input coordinates independently. -/
private def productDirection : Direction 1 := Direction.ofPair ⟨productPoint.re, productPoint.im⟩ (by decide)

/-- All three actual positive scalar inputs have their derived original positive-axis directions. -/
private theorem directions : leftDirection = Direction.one ∧ rightDirection = Direction.one ∧
    productDirection = Direction.one :=
  ⟨Direction.ofPair_scalar leftPoint.re (by decide), Direction.ofPair_scalar rightPoint.re (by decide),
    Direction.ofPair_scalar productPoint.re (by decide)⟩

/-- Retain the first input's original canonical lifted direction. -/
private def leftLift := Lifted.positiveTurn (by decide : (0 : Rational) < 1) leftDirection

/-- Retain the second input's original canonical lifted direction. -/
private def rightLift := Lifted.positiveTurn (by decide : (0 : Rational) < 1) rightDirection

/-- Compute and retain the actual lifted product once. -/
private def liftedProduct := Lifted.compose leftLift rightLift

/-- Retain the selected original product input's canonical positive branch. -/
private def targetLift := Lifted.positiveTurn (by decide : (0 : Rational) < 1) productDirection

/-- The retained actual lifted product projects to the same original actual product-input direction. -/
private theorem direction_eq : liftedProduct.direction = targetLift.direction := by
  change Direction.multiply leftLift.positive leftDirection rightDirection = productDirection
  rw [directions.1, directions.2.1, directions.2.2]
  exact Direction.one_multiply _ _

/-- Keep the canonical product target over the same already-computed product direction. -/
private def canonicalTarget := Lifted.positiveTurn leftLift.positive liftedProduct.direction

/-- Retain the original canonical carry correction on the same actual product cache. -/
private def canonicalCorrection :=
  Lifted.ProductCorrection.ofProduct leftLift rightLift liftedProduct canonicalTarget rfl rfl

/-- Retain the actual first factor's unchanged endpoint branch correction. -/
private def leftCorrection := Lifted.Correction.self leftLift

/-- Retain the actual second factor's unchanged endpoint branch correction. -/
private def rightCorrection := Lifted.Correction.self rightLift

/-- Compare the two genuine canonical target lifts on their same retained physical direction. -/
private def targetCorrection := Lifted.Correction.ofDirections canonicalTarget targetLift direction_eq

/-- Compute the original product correction from the actual input lifts and retained product cache. -/
private def correction := Lifted.ProductCorrection.ofCorrections canonicalCorrection
  leftCorrection rightCorrection targetCorrection liftedProduct rfl

/-- The zero product correction is derived from the actual original positive-axis carry. -/
theorem original_product_correction : correction.value = 0 := by
  have base : canonicalCorrection.value = 0 := by
    have actual := Lifted.ProductCorrection.canonical_product_value leftLift.positive
      leftDirection rightDirection liftedProduct rfl
    change canonicalCorrection.value = -Direction.carry leftLift.positive leftDirection rightDirection at actual
    rewrite [directions.1, Direction.carry_one_left] at actual
    exact actual.trans (by decide)
  have leftZero : leftCorrection.value = 0 := rfl
  have rightZero : rightCorrection.value = 0 := rfl
  have targetZero : targetCorrection.value = 0 := rfl
  have actual := Lifted.ProductCorrection.ofCorrections_value canonicalCorrection
    leftCorrection rightCorrection targetCorrection liftedProduct rfl
  change correction.value = canonicalCorrection.value + targetCorrection.value -
    leftCorrection.value - rightCorrection.value at actual
  rewrite [base, targetZero, leftZero, rightZero] at actual
  exact actual.trans (by decide)

/-- Retain the actual original canonical source loop as the common period program for normalization. -/
private def period := Circle.Logarithm.unitLoop seed

/-- The genuine product-source discrepancy is the multiple selected by its independently computed product carry.

The actual input product and complete original output bounds derive the
zero discrepancy. The original positive-axis lifts independently derive
the zero integer; the retained canonical loop supplies the period program.
-/
def original_product_period : Equivalence.NamedEquivalent
    (Transition.productBranchDiscrepancy (CoherentNamed.Coherence.exact leftPoint)
      (CoherentNamed.Coherence.exact rightPoint) (CoherentNamed.Coherence.exact productPoint) left right product).name
    (Coherent.Additive.Multiple.intMultiple correction.value period.2.integralSum).name := by
  have leftOutput : Equivalence.NamedEquivalent leftPath.integralSum.name left.output.name :=
    (Arithmetic.Add.coherentAdd_zero_left leftPath.integralSum).symm.trans
      ((Congruence.coherentAdd_respects _ _ _ _ seedZero.symm (Equivalence.NamedEquivalent.refl _)).trans
        leftPath.reconstruct)
  have rightOutput : Equivalence.NamedEquivalent rightPath.integralSum.name right.output.name :=
    (Arithmetic.Add.coherentAdd_zero_left rightPath.integralSum).symm.trans
      ((Congruence.coherentAdd_respects _ _ _ _ seedZero.symm (Equivalence.NamedEquivalent.refl _)).trans
        rightPath.reconstruct)
  have productOutput : Equivalence.NamedEquivalent productPath.integralSum.name product.output.name :=
    (Arithmetic.Add.coherentAdd_zero_left productPath.integralSum).symm.trans
      ((Congruence.coherentAdd_respects _ _ _ _ seedZero.symm (Equivalence.NamedEquivalent.refl _)).trans
        productPath.reconstruct)
  have sourceOutput : Equivalence.NamedEquivalent product.output.name
      (CoherentNamed.add left.output right.output).name :=
    productOutput.symm.trans (original_product_source.trans
      (Congruence.coherentAdd_respects _ _ _ _ leftOutput rightOutput))
  rewrite [original_product_correction]
  exact Name.Coherent.Difference.difference_zero_of_equivalent _ _ sourceOutput

/-- The source-derived product discrepancy is zero exactly at the original geometric carry zero. -/
theorem original_product_discrepancy_zero_iff :
    Equivalence.Zero.IsZero
      (Transition.productBranchDiscrepancy (CoherentNamed.Coherence.exact leftPoint)
        (CoherentNamed.Coherence.exact rightPoint) (CoherentNamed.Coherence.exact productPoint) left right product) ↔
      correction.value = 0 :=
  Circle.Logarithm.Period.isZero_iff_of_reading seed period.1 period.2 rfl _ correction.value original_product_period

/-- The original actual product-law output comparison holds exactly at its geometry-selected coefficient zero. -/
theorem original_product_law_iff :
    Nonempty (Equivalence.NamedEquivalent product.output.name (CoherentNamed.add left.output right.output).name) ↔
      correction.value = 0 :=
  Circle.Logarithm.Period.equivalent_iff_of_reading seed period.1 period.2 rfl _ _
    correction.value original_product_period

/-- Actual retained source comparisons and the computed zero carry derive the original product-law output equality. -/
def original_product_law_from_source : Equivalence.NamedEquivalent product.output.name
    (CoherentNamed.add left.output right.output).name :=
  by
    have reading := original_product_period
    rewrite [original_product_correction] at reading
    exact Name.Coherent.Difference.equivalent_of_difference_zero _ _ reading

/-- The supplied original product discrepancy has a unique signed canonical-source coefficient. -/
theorem original_product_period_unique (count : Int)
    (reading : Equivalence.NamedEquivalent
      (Transition.productBranchDiscrepancy (CoherentNamed.Coherence.exact leftPoint)
        (CoherentNamed.Coherence.exact rightPoint) (CoherentNamed.Coherence.exact productPoint) left right product).name
      (Coherent.Additive.Multiple.intMultiple count period.2.integralSum).name) : count = correction.value :=
  Circle.Logarithm.Period.coefficient_unique_of_readings seed period.1 period.2 rfl _ count correction.value
    reading original_product_period

end TestPurelib.Approximation.Gaussian.Logarithm.Product
