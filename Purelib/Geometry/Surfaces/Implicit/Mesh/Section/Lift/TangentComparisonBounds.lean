module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent.Comparison
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling.Spatial.Tangent
import Purelib.Geometry.Surfaces.Implicit.Segment
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
import Purelib.Geometry.Space.Box.Tetrahedra
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Bounds for corrected secants of original retained implicit samples

The original mass floor pays the normalized endpoint remainder. The
original spatial modulus bounds the polynomial affine error, and the
retained clock derivative floor pays the corrected tangent projection.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CrossingSample

open Purelib.Algebra.FiniteSum.Fin.Rational (maximum le_maximum maximum_le maximum_nonnegative)
open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct abs_of_nonnegative abs_sub_comm_direct)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights} {first last : ConvexWeights} {firstDepth lastDepth : Nat}

/-- Spatial addition sums the two values in each original coordinate. -/
public theorem coordinate_add (left right : Vector3 Rational) (axis : Fin 3) :
    spatialCoordinate (left.add right) axis = spatialCoordinate left axis + spatialCoordinate right axis := by
  have every : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  rcases every axis with h | h | h <;> subst axis <;> rfl

/-- Spatial subtraction reads the difference in the same original coordinate. -/
public theorem coordinate_sub (left right : Vector3 Rational) (axis : Fin 3) :
    spatialCoordinate (left.sub right) axis = spatialCoordinate left axis - spatialCoordinate right axis := by
  have every : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  rcases every axis with h | h | h <;> subst axis <;> rfl

/-- Spatial scaling multiplies each original rational coordinate. -/
public theorem coordinate_scale (value : Rational) (direction : Vector3 Rational) (axis : Fin 3) :
    spatialCoordinate (direction.scale value) axis = value * spatialCoordinate direction axis := by
  have every : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  rcases every axis with h | h | h <;> subst axis <;> rfl

/-- The absolute spatial pairing is paid by its actual coordinatewise magnitudes. -/
private theorem dot_abs_le (left right : Vector3 Rational) (allowance : Fin 3 → Rational)
    (paid : ∀ axis, Fraction.abs (spatialCoordinate right axis) ≤ allowance axis) :
    Fraction.abs (left.dot right) ≤
      SecantRanges.coordinatePairing (fun axis => Fraction.abs (spatialCoordinate left axis)) allowance := by
  have term (axis : Fin 3) :
      Fraction.abs (spatialCoordinate left axis * spatialCoordinate right axis) ≤
        Fraction.abs (spatialCoordinate left axis) * allowance axis := by
    rw [abs_mul_direct]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct (paid axis) (Arithmetic.abs_nonneg_direct _)
  change Fraction.abs (left.t * right.t + left.r * right.r + left.s * right.s) ≤
    Fraction.abs left.t * allowance 0 + Fraction.abs left.r * allowance 1 + Fraction.abs left.s * allowance 2
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct (term 0) (term 1))) (term 2))

/-- The coordinate allowance for the fixed-clock remainder plus the actual clock-direction change. -/
private def uncorrectedAllowance (initial : (seed.withWeights first).CrossingSample firstDepth)
    (target : (seed.withWeights last).CrossingSample lastDepth) (budget : Rational) : Fin 3 → Rational :=
  let clockPayment := seed.spatialClockAllowance budget initial.bracket.lowerValue target.bracket.interval.width
  fun axis =>
    let endpoint := seed.endpointAllowance budget axis
    budget * endpoint / seed.massFloor + (2 * endpoint) * clockPayment

/-- The original polynomial secant coefficients on the enclosing spatial leaf pay the actual affine error. -/
private def ambientAllowance (seed : FaceLift prepared index weights) (diameter : Rational) : Rational :=
  let child := input.partition.leaves.get (divNat seed.cell)
  let radius := maximum (fun axis => (child.axis axis).magnitude)
  let coefficient := equation.secantWidthCoefficient radius
  (coefficient 0 + coefficient 1 + coefficient 2) * diameter ^ 2

/-- Compute the corrected tangent allowance from the two original retained finite readings.

The mass and clock payments remain distinct. The original positive
clock floor pays both the affine equation error and the projection of
the spatial remainder, using the initial observed gradient.
-/
public def reweightTangentAllowance (initial : (seed.withWeights first).CrossingSample firstDepth)
    (target : (seed.withWeights last).CrossingSample lastDepth)
    (derivatives : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell)))
    (budget : Rational) : Fin 3 → Rational :=
  let remainder := uncorrectedAllowance initial target budget
  let diameter := maximum (seed.spatialCoordinateAllowance budget
    initial.bracket.lowerValue target.bracket.interval.width)
  let gradient := PolynomialJet.gradient derivatives 2 initial.point
  let projection := SecantRanges.coordinatePairing (fun axis => Fraction.abs (spatialCoordinate gradient axis))
    remainder
  let residual := Fraction.abs target.bracket.lowerValue + Fraction.abs initial.bracket.lowerValue
  let correction := (projection + (residual + ambientAllowance seed diameter)) / (seed.attempt.clockFloor / 2)
  let clock := (seed.withWeights first).clockDirection
  fun axis => remainder axis + Fraction.abs (spatialCoordinate clock axis) * correction

/-- The actual corrected first-order secant error is at most its computed original-sample allowance.

The budget pays the true change in original face weights. The two
finite brackets retain their original residuals and the initial
interior cutoff supplies the retained positive derivative floor.
-/
public theorem displacement_sub_reweight_tangent_abs_le
    (initial : (seed.withWeights first).CrossingSample firstDepth)
    (target : (seed.withWeights last).CrossingSample lastDepth)
    (derivatives : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell)))
    (sufficient : (seed.withWeights first).interiorDepth ≤ firstDepth)
    (budget : Rational) (paid : weightGap first last ≤ budget) (axis : Fin 3) :
    let gradient := PolynomialJet.gradient derivatives 2 initial.point
    let clock := (seed.withWeights first).clockDirection
    let tangent := seed.reweightTangent first last initial.bracket.interval.lower
    Fraction.abs (spatialCoordinate ((target.position.sub initial.position).sub
      (Transversal.tangent gradient clock tangent)) axis) ≤
      reweightTangentAllowance initial target derivatives budget axis := by
  let origin := seed.withWeights first
  let next := seed.withWeights last
  let time := initial.bracket.interval.lower
  let clockGap := target.bracket.interval.lower - time
  let clock := origin.clockDirection
  let gradient := PolynomialJet.gradient derivatives 2 initial.point
  let tangent := seed.reweightTangent first last time
  let remainder := (seed.reweightRemainder first last time).add ((next.clockDirection.sub clock).scale clockGap)
  let allowed := uncorrectedAllowance initial target budget
  let diameter := maximum (seed.spatialCoordinateAllowance budget
    initial.bracket.lowerValue target.bracket.interval.width)
  let residual := Fraction.abs target.bracket.lowerValue + Fraction.abs initial.bracket.lowerValue
  let affineError := SecantRanges.affineError equation initial.point target.point
  let projection := SecantRanges.coordinatePairing (fun axis => Fraction.abs (spatialCoordinate gradient axis))
    allowed
  let floor := seed.attempt.clockFloor / 2
  let pivot := gradient.dot clock
  have floorPositive : 0 < floor := Field.div_pos_direct seed.admitted.clockPositive (by decide +kernel)
  have floor_le : floor ≤ pivot := initial.gradient_dot_clockDirection_ge derivatives sufficient
  have pivotPositive := floorPositive.trans_le floor_le
  have clocks : Fraction.abs clockGap ≤
      seed.spatialClockAllowance budget initial.bracket.lowerValue target.bracket.interval.width :=
    (abs_sub_comm_direct _ _).le.trans (spatialClockGap_le initial target budget paid)
  have remainderPaid (coordinate : Fin 3) : Fraction.abs (spatialCoordinate remainder coordinate) ≤
      allowed coordinate := by
    have fixed := seed.reweightRemainder_abs_le first last time initial.clock budget paid coordinate
    have changing : Fraction.abs (spatialCoordinate next.clockDirection coordinate -
        spatialCoordinate clock coordinate) ≤ 2 * seed.endpointAllowance budget coordinate :=
      (abs_sub_comm_direct _ _).le.trans (seed.spatialClockDirectionGap_le first last budget paid coordinate)
    change Fraction.abs (spatialCoordinate
      ((seed.reweightRemainder first last time).add ((next.clockDirection.sub clock).scale clockGap)) coordinate) ≤ _
    rw [coordinate_add, coordinate_scale, coordinate_sub]
    have product := Arithmetic.mul_le_mul_direct clocks changing (Arithmetic.abs_nonneg_direct _)
      ((Arithmetic.abs_nonneg_direct _).trans clocks)
    rw [mul_comm (seed.spatialClockAllowance budget initial.bracket.lowerValue target.bracket.interval.width)
      (2 * seed.endpointAllowance budget coordinate)] at product
    exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct fixed
      ((abs_mul_direct _ _).le.trans product))
  have ambientPaid : Fraction.abs affineError ≤ ambientAllowance seed diameter := by
    let child := input.partition.leaves.get (divNat seed.cell)
    have magnitudes (coordinate : Fin 3) : (child.axis coordinate).magnitude ≤
        maximum (fun slot => (child.axis slot).magnitude) := le_maximum _ coordinate
    have gaps (coordinate : Fin 3) : Fraction.abs (target.point coordinate - initial.point coordinate) ≤ diameter :=
      (abs_sub_comm_direct _ _).le.trans ((spatialPointGap_le initial target budget paid coordinate).trans
        (le_maximum _ coordinate))
    exact SecantRanges.abs_affineError_le_of_gaps equation initial.in_leaf target.in_leaf magnitudes gaps
  have startingResidual : Fraction.abs (target.bracket.lowerValue - initial.bracket.lowerValue) ≤ residual := by
    rw [sub_eq_add_neg]
    exact (abs_add_le_direct _ _).trans
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (abs_neg_direct _).le)
  let correction := target.bracket.lowerValue - initial.bracket.lowerValue - affineError - gradient.dot remainder
  have numeratorBound : Fraction.abs correction ≤ projection + (residual + ambientAllowance seed diameter) := by
    change Fraction.abs
      ((target.bracket.lowerValue - initial.bracket.lowerValue - affineError) - gradient.dot remainder) ≤ _
    rw [sub_eq_add_neg (target.bracket.lowerValue - initial.bracket.lowerValue - affineError),
      sub_eq_add_neg (target.bracket.lowerValue - initial.bracket.lowerValue)]
    have ambient := (abs_add_le_direct (target.bracket.lowerValue - initial.bracket.lowerValue) (-affineError)).trans
      (Arithmetic.add_le_add_direct startingResidual ((abs_neg_direct _).le.trans ambientPaid))
    exact (abs_add_le_direct _ _).trans ((Arithmetic.add_le_add_direct ambient
      ((abs_neg_direct _).le.trans (dot_abs_le gradient remainder allowed remainderPaid))).trans_eq (add_comm _ _))
  have quotientBound : Fraction.abs (correction / pivot) ≤
      (projection + (residual + ambientAllowance seed diameter)) / floor := by
    have inverseNonnegative := (Field.inv_pos_direct pivotPositive).le
    rw [Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct, abs_of_nonnegative inverseNonnegative,
      ← Fraction.Field.div_eq_mul_inv_direct]
    exact (Field.divide_mono numeratorBound pivotPositive).trans
      (Field.div_le_div_of_nonneg_left_direct ((Arithmetic.abs_nonneg_direct _).trans numeratorBound)
        floorPositive floor_le)
  have observed := displacement_sub_reweight_tangent seed first last initial target derivatives sufficient
  have reading : spatialCoordinate ((target.position.sub initial.position).sub
      (Transversal.tangent gradient clock tangent)) axis =
      spatialCoordinate remainder axis + spatialCoordinate clock axis * (correction / pivot) := by
    dsimp only at observed
    rw [observed, Transversal.tangent_eq]
    repeat first
      | rewrite [coordinate_add]
      | rewrite [coordinate_sub]
      | rewrite [coordinate_scale]
    dsimp only [correction, pivot, affineError]
    repeat rewrite [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  dsimp only
  rw [reading]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct (remainderPaid axis)
    ((abs_mul_direct _ _).le.trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct quotientBound (Arithmetic.abs_nonneg_direct _))))

/-- The fixed coefficient of the quadratic motion remainder on one original retained face. -/
private def uncorrectedRate (seed : FaceLift prepared index weights) (axis : Fin 3) : Rational :=
  let endpoint := seed.endpointAllowance 5 axis
  let clock := seed.spatialClockAllowance 5 seed.attempt.slope.magnitude 1
  5 * endpoint / seed.massFloor + (2 * endpoint) * clock

/-- The same transverse correction enters each original coordinate rate. -/
private def reweightTangentCorrection (seed : FaceLift prepared index weights) : Rational :=
  let gradient := fun axis => (seed.attempt.secants axis).range.magnitude
  let projection := SecantRanges.coordinatePairing gradient (uncorrectedRate seed)
  let affine := ambientAllowance seed (maximum seed.spatialRate)
  let residual := 2 * seed.attempt.slope.magnitude
  (projection + (residual + affine)) / (seed.attempt.clockFloor / 2)

/-- One original compact face coefficient controls the corrected secant at every dyadic scale. -/
public def reweightTangentRate (seed : FaceLift prepared index weights) : Fin 3 → Rational :=
  let child := input.partition.leaves.get (divNat seed.cell)
  let correction := reweightTangentCorrection seed
  fun axis => uncorrectedRate seed axis + (child.axis axis).width * correction

/-- Read two original coordinate rates using the same face correction. -/
public def reweightTangentRates (seed : FaceLift prepared index weights) (first last : Fin 3) :
    Rational × Rational :=
  let child := input.partition.leaves.get (divNat seed.cell)
  let correction := reweightTangentCorrection seed
  ⟨uncorrectedRate seed first + (child.axis first).width * correction,
    uncorrectedRate seed last + (child.axis last).width * correction⟩

/-- The shared correction preserves both selected original coordinate coefficients. -/
public theorem reweightTangentRates_eq (seed : FaceLift prepared index weights) (first last : Fin 3) :
    reweightTangentRates seed first last =
      (reweightTangentRate seed first, reweightTangentRate seed last) := (rfl)

/-- With squared-scale bracket depths, the full computed secant allowance decreases quadratically.

The rate depends only on the same original face. Both original clock
residuals reach the square of the spatial scale, while the corresponding
spatial motion and clock variation reach the first power.
-/
public theorem reweightTangentAllowance_le_halfPower
    (initial : (seed.withWeights first).CrossingSample firstDepth)
    (target : (seed.withWeights last).CrossingSample lastDepth)
    (derivatives : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell)))
    (depth : Nat) (firstDeep : depth + depth ≤ firstDepth) (lastDeep : depth + depth ≤ lastDepth)
    (paid : weightGap first last ≤ 5 * (1 / 2 : Rational) ^ depth) (axis : Fin 3) :
    let scale := (1 / 2 : Rational) ^ depth
    reweightTangentAllowance initial target derivatives (5 * scale) axis ≤ reweightTangentRate seed axis * scale ^ 2 :=
  by
    let scale := (1 / 2 : Rational) ^ depth
    let budget := 5 * scale
    let child := input.partition.leaves.get (divNat seed.cell)
    let gradient := PolynomialJet.gradient derivatives 2 initial.point
    let gradientBound := fun coordinate => (seed.attempt.secants coordinate).range.magnitude
    let clock := (seed.withWeights first).clockDirection
    let magnitude := seed.attempt.slope.magnitude
    let clockBudget := seed.spatialClockAllowance budget initial.bracket.lowerValue target.bracket.interval.width
    let clockRate := seed.spatialClockAllowance 5 magnitude 1
    let allowed := uncorrectedAllowance initial target budget
    let rate := uncorrectedRate seed
    let diameter := maximum (seed.spatialCoordinateAllowance budget
      initial.bracket.lowerValue target.bracket.interval.width)
    let diameterRate := maximum seed.spatialRate
    let projection := SecantRanges.coordinatePairing (fun coordinate =>
      Fraction.abs (spatialCoordinate gradient coordinate)) allowed
    let projectionRate := SecantRanges.coordinatePairing gradientBound rate
    let residual := Fraction.abs target.bracket.lowerValue + Fraction.abs initial.bracket.lowerValue
    let floor := seed.attempt.clockFloor / 2
    have scaleNonnegative : 0 ≤ scale := Arithmetic.pow_nonneg_direct (by decide +kernel) _
    have floorPositive : 0 < floor := Field.div_pos_direct seed.admitted.clockPositive (by decide +kernel)
    have firstSpatial := (Nat.le_add_right depth depth).trans firstDeep
    have lastSpatial := (Nat.le_add_right depth depth).trans lastDeep
    have budgetNonnegative : 0 ≤ budget := Arithmetic.mul_nonneg_direct (by decide +kernel) scaleNonnegative
    have clocks : clockBudget ≤ clockRate * scale :=
      spatialClockAllowance_le_halfPower initial target depth firstSpatial lastSpatial
    have clockNonnegative : 0 ≤ clockBudget :=
      (Arithmetic.abs_nonneg_direct _).trans (spatialClockGap_le initial target budget paid)
    have endpointNonnegative (coordinate : Fin 3) : 0 ≤ seed.endpointAllowance budget coordinate :=
      (Arithmetic.abs_nonneg_direct _).trans (seed.endpointGap_le first last budget paid coordinate).1
    have allowanceNonnegative (coordinate : Fin 3) : 0 ≤ allowed coordinate := by
      have endpoint := endpointNonnegative coordinate
      exact (show (0 : Rational) = 0 + 0 by decide +kernel).le.trans
        (Arithmetic.add_le_add_direct
          (Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct budgetNonnegative endpoint) seed.massFloor_pos.le)
          (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) endpoint) clockNonnegative))
    have remainderPaid (coordinate : Fin 3) : allowed coordinate ≤ rate coordinate * scale ^ 2 := by
      have product := Arithmetic.mul_le_mul_of_nonneg_left_direct clocks
        (Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 2 by decide +kernel) (endpointNonnegative coordinate))
      calc
        _ ≤ budget * seed.endpointAllowance budget coordinate / seed.massFloor +
            (2 * seed.endpointAllowance budget coordinate) * (clockRate * scale) :=
          Arithmetic.add_le_add_direct (Basic.le_refl _) product
        _ = _ := by
          unfold budget
          rw [seed.endpointAllowance_scale]
          let endpoint := seed.endpointAllowance 5 coordinate
          change (5 * scale) * (endpoint * scale) / seed.massFloor + (2 * (endpoint * scale)) * (clockRate * scale) =
            (5 * endpoint / seed.massFloor + (2 * endpoint) * clockRate) * scale ^ 2
          rw [Fraction.Field.div_eq_mul_inv_direct ((5 * scale) * (endpoint * scale)),
            Fraction.Field.div_eq_mul_inv_direct (5 * endpoint)]
          ring1
    have gradientPaid (coordinate : Fin 3) : Fraction.abs (spatialCoordinate gradient coordinate) ≤
        gradientBound coordinate := by
      have axes : graphAxes 2 = ⟨0, 1, 2⟩ := rfl
      unfold gradient gradientBound
      rw [PolynomialJet.gradient_original, axes]
      let component := fun slot => (equation.coordinateDerivative slot).eval initial.point
      change Fraction.abs (spatialCoordinate ⟨component 0, component 1, component 2⟩ coordinate) ≤
        (seed.attempt.secants coordinate).range.magnitude
      rw [spatialCoordinate_assembled]
      exact Interval.Bounds.abs_le_magnitude ((seed.attempt.secants coordinate).derivative_contains initial.in_leaf)
    have projectionPaid : projection ≤ projectionRate * scale ^ 2 := by
      have term (coordinate : Fin 3) :
          Fraction.abs (spatialCoordinate gradient coordinate) * allowed coordinate ≤
            gradientBound coordinate * (rate coordinate * scale ^ 2) :=
        Arithmetic.mul_le_mul_direct (gradientPaid coordinate) (remainderPaid coordinate)
          (allowanceNonnegative coordinate) ((seed.attempt.secants coordinate).range.magnitude_nonneg)
      refine (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (term 0) (term 1)) (term 2)).trans_eq ?_
      dsimp only [projectionRate, SecantRanges.coordinatePairing]
      ring1
    have diameterPaid : diameter ≤ diameterRate * scale := by
      apply maximum_le _ (Arithmetic.mul_nonneg_direct (maximum_nonnegative _) scaleNonnegative)
      intro coordinate
      exact (spatialCoordinateAllowance_le_halfPower initial target depth firstSpatial lastSpatial coordinate).trans
        (Arithmetic.mul_le_mul_of_nonneg_right_direct (le_maximum seed.spatialRate coordinate) scaleNonnegative)
    have ambientPaid : ambientAllowance seed diameter ≤ ambientAllowance seed diameterRate * scale ^ 2 := by
      let radius := maximum (fun coordinate => (child.axis coordinate).magnitude)
      let coefficient := equation.secantWidthCoefficient radius
      have nonnegative (coordinate : Fin 3) : 0 ≤ coefficient coordinate :=
        (equation.secantWidthCoefficient_order coordinate (maximum_nonnegative _) (Basic.le_refl radius)).1
      have sumNonnegative : 0 ≤ coefficient 0 + coefficient 1 + coefficient 2 :=
        (show (0 : Rational) = 0 + 0 + 0 by decide +kernel).le.trans
          (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (nonnegative 0) (nonnegative 1))
            (nonnegative 2))
      have power := Arithmetic.pow_le_pow_direct (maximum_nonnegative _) diameterPaid 2
      refine (Arithmetic.mul_le_mul_of_nonneg_left_direct power sumNonnegative).trans_eq ?_
      unfold ambientAllowance
      rw [Fraction.Field.mul_pow_direct]
      ring1
    have doubled : (1 / 2 : Rational) ^ (depth + depth) = scale ^ 2 := by
      dsimp only [scale]
      rw [pow_add, pow_two]
    have residualPaid : residual ≤ (2 * magnitude) * scale ^ 2 := by
      have left : Fraction.abs initial.bracket.lowerValue ≤ magnitude * ((1 / 2 : Rational) ^ (depth + depth)) :=
        initial.residual_abs_le_halfPower _ firstDeep
      have right : Fraction.abs target.bracket.lowerValue ≤ magnitude * ((1 / 2 : Rational) ^ (depth + depth)) :=
        target.residual_abs_le_halfPower _ lastDeep
      rw [doubled] at left right
      exact (Arithmetic.add_le_add_direct right left).trans_eq (by ring1)
    let actualNumerator := projection + (residual + ambientAllowance seed diameter)
    let rateNumerator := projectionRate + (2 * magnitude + ambientAllowance seed diameterRate)
    have numeratorPaid : actualNumerator ≤ rateNumerator * scale ^ 2 := by
      exact (Arithmetic.add_le_add_direct projectionPaid
        (Arithmetic.add_le_add_direct residualPaid ambientPaid)).trans_eq (by unfold rateNumerator; ring1)
    have numeratorNonnegative : 0 ≤ actualNumerator := by
      have grad (coordinate : Fin 3) : 0 ≤
          Fraction.abs (spatialCoordinate gradient coordinate) * allowed coordinate :=
        Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct _) (allowanceNonnegative coordinate)
      have proj : 0 ≤ projection := (show (0 : Rational) = 0 + 0 + 0 by decide +kernel).le.trans
        (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (grad 0) (grad 1)) (grad 2))
      have rest : 0 ≤ residual := (show (0 : Rational) = 0 + 0 by decide +kernel).le.trans
        (Arithmetic.add_le_add_direct (Arithmetic.abs_nonneg_direct _) (Arithmetic.abs_nonneg_direct _))
      have ambient : 0 ≤ ambientAllowance seed diameter := by
        let radius := maximum (fun coordinate => (child.axis coordinate).magnitude)
        have width (coordinate : Fin 3) : 0 ≤ equation.secantWidthCoefficient radius coordinate :=
          (equation.secantWidthCoefficient_order coordinate (maximum_nonnegative _) (Basic.le_refl radius)).1
        exact Arithmetic.mul_nonneg_direct ((show (0 : Rational) = 0 + 0 + 0 by decide +kernel).le.trans
          (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (width 0) (width 1)) (width 2)))
          (Arithmetic.sq_nonneg_direct _)
      exact (show (0 : Rational) = 0 + (0 + 0) by decide +kernel).le.trans
        (Arithmetic.add_le_add_direct proj (Arithmetic.add_le_add_direct rest ambient))
    have quotientPaid : actualNumerator / floor ≤ (rateNumerator * scale ^ 2) / floor :=
      Field.divide_mono numeratorPaid floorPositive
    have clockPaid : Fraction.abs (spatialCoordinate clock axis) ≤ (child.axis axis).width :=
      (seed.withWeights first).spatialClockDirection_abs_le axis
    have factored := Arithmetic.mul_le_mul_direct clockPaid quotientPaid
      (Field.div_nonneg_direct numeratorNonnegative floorPositive.le) (child.axis axis).width_nonneg
    refine (Arithmetic.add_le_add_direct (remainderPaid axis) factored).trans_eq ?_
    change rate axis * scale ^ 2 + (child.axis axis).width * (rateNumerator * scale ^ 2 / floor) =
      (rate axis + (child.axis axis).width * (rateNumerator / floor)) * scale ^ 2
    rw [Fraction.Field.div_eq_mul_inv_direct (rateNumerator * scale ^ 2),
      Fraction.Field.div_eq_mul_inv_direct rateNumerator]
    ring1

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CrossingSample
