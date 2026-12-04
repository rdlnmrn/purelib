module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.Transversal.Variation
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling.Spatial.Tangent
public import Purelib.Geometry.Surfaces.Implicit.Jet.Polynomial
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Polynomial.Multivariate.Rational.Bounds
import Purelib.Tactic.Ring

/-! # Weighted period input bounds on one original implicit face

Each cached derivative polynomial is bounded by its actual original
interval and varies at its original Horner rate. The other three vector
inputs use the same face's retained normalized-chart movements.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Algebra.FiniteSum.Fin.Rational (maximum maximum_nonnegative le_maximum)
open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Transversal (WeightedInput)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights}
  {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
  {firstWeights lastWeights : ConvexWeights}

/-- The weighted period uses the actual crossing clock, original frame and ambient derivative bank. -/
public def CrossingSample.weightedPeriodInput {lifted : FaceLift prepared index newWeights}
    (sample : lifted.CrossingSample depth) (jet : PolynomialJet first) (_same : lifted.cell = seed.cell)
    (scale auxiliary : Rational) : WeightedInput :=
  let time := sample.bracket.interval.lower
  ⟨scale, auxiliary, PolynomialJet.gradient first 2 sample.point, lifted.clockDirection,
    lifted.chartTangent 0 time, lifted.chartTangent 1 time, jet.hessian 2 sample.point⟩

/-- Read back the exact retained clock and jet inputs to the weighted original period. -/
public theorem CrossingSample.weightedPeriodInput_eq {lifted : FaceLift prepared index newWeights}
    (sample : lifted.CrossingSample depth) (jet : PolynomialJet first) (same : lifted.cell = seed.cell)
    (scale auxiliary : Rational) :
    sample.weightedPeriodInput jet same scale auxiliary =
      ⟨scale, auxiliary, PolynomialJet.gradient first 2 sample.point, lifted.clockDirection,
        lifted.chartTangent 0 sample.bracket.interval.lower, lifted.chartTangent 1 sample.bracket.interval.lower,
        jet.hessian 2 sample.point⟩ := (rfl)

/-- An actual crossing input uses its original radial weight and signed period evaluation. -/
public theorem CrossingSample.weightedPeriodInput_value {lifted : FaceLift prepared index newWeights}
    (sample : lifted.CrossingSample depth) (jet : PolynomialJet first) (same : lifted.cell = seed.cell)
    (scale auxiliary : Rational) :
    (sample.weightedPeriodInput jet same scale auxiliary).value = scale *
      Transversal.periodDensity (PolynomialJet.gradient first 2 sample.point) lifted.clockDirection
        (lifted.chartTangent 0 sample.bracket.interval.lower) (lifted.chartTangent 1 sample.bracket.interval.lower)
        (jet.hessian 2 sample.point) auxiliary := by
  rw [WeightedInput.value_eq]
  rfl

/-- With axis two selected last, the weighted gradient reads the exact original derivative coordinate. -/
private theorem gradient_coordinate (point : Fin 3 → Rational) (axis : Fin 3) :
    spatialCoordinate (PolynomialJet.gradient first 2 point) axis = (first.polynomials.get axis).eval point := by
  rw [PolynomialJet.gradient_original]
  let evaluate := fun index => (equation.coordinateDerivative index).eval point
  change spatialCoordinate ⟨evaluate 0, evaluate 1, evaluate 2⟩ axis = _
  rw [spatialCoordinate_assembled, first.polynomials_eq]

/-- The displayed Hessian row selected by its original coordinate index. -/
private def hessianRow (matrix : Matrix3 Rational) (row : Fin 3) : Vector3 Rational :=
  Fin.cases matrix.rowT (Fin.cases matrix.rowR (Fin.cases matrix.rowS Fin.elim0)) row

/-- Each original Hessian row uses the two exact ambient derivative indices. -/
private theorem hessian_coordinate (jet : PolynomialJet first) (point : Fin 3 → Rational) (row axis : Fin 3) :
    spatialCoordinate (hessianRow (jet.hessian 2 point) row) axis =
      ((jet.seconds.get row).get axis).eval point := by
  rw [jet.hessian_original]
  let evaluated := fun row column => ((equation.coordinateDerivative row).coordinateDerivative column).eval point
  have rows : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 := by decide +kernel
  rcases rows row with equal | equal | equal <;> cases equal
  · change spatialCoordinate ⟨evaluated 0 0, evaluated 0 1, evaluated 0 2⟩ axis = _
    rw [spatialCoordinate_assembled, jet.second_original]
  · change spatialCoordinate ⟨evaluated 1 0, evaluated 1 1, evaluated 1 2⟩ axis = _
    rw [spatialCoordinate_assembled, jet.second_original]
  · change spatialCoordinate ⟨evaluated 2 0, evaluated 2 1, evaluated 2 2⟩ axis = _
    rw [spatialCoordinate_assembled, jet.second_original]

/-- The original spatial coordinate radius used by the derivative Horner bounds. -/
private def leafRadiusSq (seed : FaceLift prepared index weights) : Rational :=
  maximum (fun axis => ((input.partition.leaves.get (divNat seed.cell)).axis axis).squareBound)

/-- The squared derivative motion rate uses the exact original leaf and coefficient table. -/
private def polynomialRateSq (seed : FaceLift prepared index weights) (polynomial : Sparse Rational 3) : Rational :=
  (Sparse.Bounds.bounds polynomial seed.leafRadiusSq).slope * seed.spatialRateSq

/-- Each original vector coordinate uses its retained derivative range or original chart bound. -/
private def inputCoordinateRadiusSq (jet : PolynomialJet first) (group : Fin 7) : Fin 3 → Rational :=
  let leaf := input.partition.leaves.get (divNat seed.cell)
  let hessian := fun row axis => ((jet.secondBounds.get row).get axis).squareBound
  Fin.cases (fun axis => (first.bounds.get axis).squareBound)
    (Fin.cases (fun axis => (leaf.axis axis).width ^ 2)
      (Fin.cases (fun axis => (seed.spatialTangentMagnitude 0 axis) ^ 2)
        (Fin.cases (fun axis => (seed.spatialTangentMagnitude 1 axis) ^ 2)
          (Fin.cases (hessian 0) (Fin.cases (hessian 1) (Fin.cases (hessian 2) Fin.elim0)))))) group

/-- Each original vector coordinate uses the corresponding geometric squared movement rate. -/
private def inputCoordinateRateSq (jet : PolynomialJet first) (group : Fin 7) : Fin 3 → Rational :=
  let hessian := fun row axis => seed.polynomialRateSq ((jet.seconds.get row).get axis)
  Fin.cases (fun axis => seed.polynomialRateSq (first.polynomials.get axis))
    (Fin.cases (fun axis => (2 * seed.endpointAllowance 5 axis) ^ 2)
      (Fin.cases (fun axis => (seed.spatialTangentRate 0 axis) ^ 2)
        (Fin.cases (fun axis => (seed.spatialTangentRate 1 axis) ^ 2)
          (Fin.cases (hessian 0) (Fin.cases (hessian 1) (Fin.cases (hessian 2) Fin.elim0)))))) group

/-- One squared radius bounds both unit scalar inputs and all carried vector coordinates. -/
public def weightedInputRadiusSq (jet : PolynomialJet first) : Rational :=
  max 1 (maximum fun group => maximum (inputCoordinateRadiusSq jet group))

/-- One squared geometric rate pays both the radial weight and all carried vector motions. -/
public def weightedInputRateSq (jet : PolynomialJet first) : Rational :=
  max 1 (maximum fun group => maximum (inputCoordinateRateSq jet group))

/-- The weighted input radius is nonnegative. -/
public theorem weightedInputRadiusSq_nonneg (jet : PolynomialJet first) : 0 ≤ weightedInputRadiusSq jet :=
  (by decide +kernel : (0 : Rational) ≤ 1).trans (Basic.le_max_left _ _)

/-- The weighted input rate is nonnegative. -/
public theorem weightedInputRateSq_nonneg (jet : PolynomialJet first) : 0 ≤ weightedInputRateSq jet :=
  (by decide +kernel : (0 : Rational) ≤ 1).trans (Basic.le_max_left _ _)

/-- Every original vector coordinate group is among the actual seven input factors. -/
private theorem inputGroups : ∀ group : Fin 7,
    group = 0 ∨ group = 1 ∨ group = 2 ∨ group = 3 ∨ group = 4 ∨ group = 5 ∨ group = 6 := by
  decide +kernel

/-- Original interval and normalized face bounds pay every weighted input coordinate. -/
public theorem weightedInput_within (jet : PolynomialJet first)
    (crossing : (seed.withWeights firstWeights).CrossingSample depth) (scale auxiliary : Rational)
    (scaleUnit : 0 ≤ scale ∧ scale ≤ 1) (auxiliaryUnit : 0 ≤ auxiliary ∧ auxiliary ≤ 1) :
    (crossing.weightedPeriodInput jet rfl scale auxiliary).Within (weightedInputRadiusSq jet) := by
  let lifted := seed.withWeights firstWeights
  let value := crossing.weightedPeriodInput jet rfl scale auxiliary
  let range := inputCoordinateRadiusSq jet
  have scalar (item : Rational) (inside : 0 ≤ item ∧ item ≤ 1) : item ^ 2 ≤ weightedInputRadiusSq jet := by
    have sq := Arithmetic.pow_le_pow_direct inside.1 inside.2 2
    rw [one_pow] at sq
    exact sq.trans (Basic.le_max_left _ _)
  have raw (group : Fin 7) (axis : Fin 3) : spatialCoordinate (value.vector group) axis ^ 2 ≤ range group axis := by
    have tangent (direction : Fin 2) :
        spatialCoordinate (lifted.chartTangent direction crossing.bracket.interval.lower) axis ^ 2 ≤
          (seed.spatialTangentMagnitude direction axis) ^ 2 := by
      have sq := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _)
        (seed.spatialTangent_abs_le firstWeights direction axis crossing.bracket.interval.lower crossing.clock) 2
      rw [Bounds.Abs.abs_sq_direct] at sq
      exact sq
    have second (row : Fin 3) : spatialCoordinate (hessianRow (jet.hessian 2 crossing.point) row) axis ^ 2 ≤
        ((jet.secondBounds.get row).get axis).squareBound := by
      rw [hessian_coordinate]
      exact Interval.Bounds.sq_le_squareBound (jet.second_contains row axis crossing.in_leaf)
    rcases inputGroups group with eq | eq | eq | eq | eq | eq | eq <;> cases eq
    · change spatialCoordinate (PolynomialJet.gradient first 2 crossing.point) axis ^ 2 ≤ _
      rw [gradient_coordinate]
      exact Interval.Bounds.sq_le_squareBound (first.containsPolynomial axis crossing.in_leaf)
    · have sq := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _)
        (lifted.spatialClockDirection_abs_le axis) 2
      rw [Bounds.Abs.abs_sq_direct] at sq
      exact sq
    · exact tangent 0
    · exact tangent 1
    · exact second 0
    · exact second 1
    · exact second 2
  exact ⟨scalar _ scaleUnit, scalar _ auxiliaryUnit, fun group axis => (raw group axis).trans
    ((le_maximum (range group) axis).trans
      ((le_maximum (fun group => maximum (range group)) group).trans (Basic.le_max_right _ _)))⟩

/-- The actual weighted inputs obey the original common dyadic spatial rate at a fixed auxiliary tag. -/
public theorem weightedInput_gap (jet : PolynomialJet first)
    (initial : (seed.withWeights firstWeights).CrossingSample firstDepth)
    (last : (seed.withWeights lastWeights).CrossingSample lastDepth) (spatialDepth : Nat)
    (earlyDeep : spatialDepth ≤ firstDepth) (lateDeep : spatialDepth ≤ lastDepth)
    (paid : weightGap firstWeights lastWeights ≤ 5 * (1 / 2 : Rational) ^ spatialDepth)
    (firstScale lastScale auxiliary : Rational)
    (paidScale : Fraction.abs (firstScale - lastScale) ≤ (1 / 2 : Rational) ^ spatialDepth) :
    (initial.weightedPeriodInput jet rfl firstScale auxiliary).Gap
      (last.weightedPeriodInput jet rfl lastScale auxiliary)
      (weightedInputRateSq jet * ((1 / 2 : Rational) ^ spatialDepth) ^ 2) := by
  let left := initial.weightedPeriodInput jet rfl firstScale auxiliary
  let right := last.weightedPeriodInput jet rfl lastScale auxiliary
  let scale := (1 / 2 : Rational) ^ spatialDepth
  let rate := inputCoordinateRateSq jet
  have distanceNonnegative : 0 ≤ weightedInputRateSq jet * scale ^ 2 :=
    Arithmetic.mul_nonneg_direct (weightedInputRateSq_nonneg jet) (Arithmetic.sq_nonneg_direct _)
  have squared {gap bound : Rational} (paid : Fraction.abs gap ≤ bound * scale) : gap ^ 2 ≤ bound ^ 2 * scale ^ 2 := by
    have inequality := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) paid 2
    rw [Bounds.Abs.abs_sq_direct, Fraction.Field.mul_pow_direct] at inequality
    exact inequality
  have raw (group : Fin 7) (axis : Fin 3) :
      (spatialCoordinate (left.vector group) axis - spatialCoordinate (right.vector group) axis) ^ 2 ≤
        rate group axis * scale ^ 2 := by
    have polynomial (coefficient : Sparse Rational 3) :
        (coefficient.eval initial.point - coefficient.eval last.point) ^ 2 ≤
          seed.polynomialRateSq coefficient * scale ^ 2 := by
      have gap := spatialPolynomialGapSq_le_halfPower initial last spatialDepth earlyDeep lateDeep paid coefficient
      change _ ≤ (Sparse.Bounds.bounds coefficient seed.leafRadiusSq).slope *
        (seed.spatialRateSq * scale ^ 2) at gap
      exact gap.trans_eq (mul_assoc _ _ _).symm
    have second (row : Fin 3) :
        (spatialCoordinate (hessianRow (jet.hessian 2 initial.point) row) axis -
          spatialCoordinate (hessianRow (jet.hessian 2 last.point) row) axis) ^ 2 ≤
          seed.polynomialRateSq ((jet.seconds.get row).get axis) * scale ^ 2 := by
      rw [hessian_coordinate, hessian_coordinate]
      exact polynomial _
    rcases inputGroups group with eq | eq | eq | eq | eq | eq | eq <;> cases eq
    · change (spatialCoordinate (PolynomialJet.gradient first 2 initial.point) axis -
        spatialCoordinate (PolynomialJet.gradient first 2 last.point) axis) ^ 2 ≤ _
      rw [gradient_coordinate, gradient_coordinate]
      exact polynomial _
    · exact squared (seed.spatialClockDirectionGap_le_halfPower firstWeights lastWeights spatialDepth paid axis)
    · exact squared (spatialTangentGap_le_halfPower initial last spatialDepth earlyDeep lateDeep paid 0 axis)
    · exact squared (spatialTangentGap_le_halfPower initial last spatialDepth earlyDeep lateDeep paid 1 axis)
    · exact second 0
    · exact second 1
    · exact second 2
  have scalePay := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) paidScale 2
  rw [Bounds.Abs.abs_sq_direct] at scalePay
  refine ⟨scalePay.trans ?_, ?_, fun group axis => (raw group axis).trans ?_⟩
  · exact (one_mul _).symm.trans_le (Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_left _ _)
      (Arithmetic.sq_nonneg_direct scale))
  · change (auxiliary - auxiliary) ^ 2 ≤ _
    rw [sub_self, zero_pow (by decide +kernel : (2 : Nat) ≠ 0)]
    exact distanceNonnegative
  · exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      ((le_maximum (rate group) axis).trans
        ((le_maximum (fun group => maximum (rate group)) group).trans (Basic.le_max_right _ _)))
      (Arithmetic.sq_nonneg_direct scale)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
