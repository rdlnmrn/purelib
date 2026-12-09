module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius.Preparation
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Power.Gaussian
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.Tactic.Ring

/-!
# Native movement payments at a retained boundary point

The original anchor, q budget and signed source determine the two
value coefficients and the uniform source allowance. The same payment
retains those scalar preparations and the positive movement tolerance
used by the original finite request.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Data.Gaussian.Power.Bounds
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound denseLipschitzBound_pos)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power (Frame)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

/-- The combined affine-value cost of q displacement and the five independent finite reading payments. -/
@[expose] public def valueMovementScale (slope residual parameterMargin : Rational) : Rational :=
  256 * slope / parameterMargin + 12 * slope + 2 * residual + 2

/-- Nonnegative same-bank value coefficients give a nonnegative combined movement cost. -/
private theorem valueMovementScale_nonnegative {slope residual parameterMargin : Rational}
    (slopeNonnegative : 0 ≤ slope) (residualNonnegative : 0 ≤ residual)
    (parameterPositive : 0 < parameterMargin) : 0 ≤ valueMovementScale slope residual parameterMargin := by
  have first := Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct
      (Fraction.Cast.Order.natCast_pos_direct (n := 256) (by decide)).le slopeNonnegative) parameterPositive.le
  have second := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 12) slopeNonnegative
  have third := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) residualNonnegative
  have sum := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct first second) third
  change 0 + 0 + 0 ≤ _ at sum
  have nonnegative : 0 ≤ 256 * slope / parameterMargin + 12 * slope + 2 * residual := by
    exact Eq.mp (congrArg (fun value : Rational =>
      value ≤ 256 * slope / parameterMargin + 12 * slope + 2 * residual) (by decide : (0 : Rational) + 0 + 0 = 0)) sum
  exact (Arithmetic.add_pos_of_nonneg_of_pos_direct nonnegative (by decide : (0 : Rational) < 2)).le

/-- Allocate one positive tolerance from the same actual source allowance and combined value cost. -/
public def valueMovementAllowance (sourceAllowance slope residual parameterMargin : Rational) : Rational :=
  min 1 (sourceAllowance / (valueMovementScale slope residual parameterMargin + 1))

/-- The internally allocated movement tolerance is positive. -/
private theorem valueMovementAllowance_positive {sourceAllowance slope residual parameterMargin : Rational}
    (sourcePositive : 0 < sourceAllowance) (slopeNonnegative : 0 ≤ slope)
    (residualNonnegative : 0 ≤ residual) (parameterPositive : 0 < parameterMargin) :
    0 < valueMovementAllowance sourceAllowance slope residual parameterMargin :=
  Basic.lt_min (by decide)
    (Field.div_pos_direct sourcePositive (Arithmetic.add_pos_of_nonneg_of_pos_direct
      (valueMovementScale_nonnegative slopeNonnegative residualNonnegative parameterPositive) (by decide)))

/-- Six independently paid displacement and observation quantities fit inside the same actual source allowance.

The two q residuals and two unit residuals are supplied as their actual sums.
Each sum can be paid by two independent half-requests. The coefficients
are the original weighted-triangle and inverse-margin factors, with no
identification of producer functions or observation clocks.
-/
private theorem valueMovementAllowance_bound {sourceAllowance slope residual parameterMargin : Rational}
    (sourcePositive : 0 < sourceAllowance) (slopeNonnegative : 0 ≤ slope)
    (residualNonnegative : 0 ≤ residual) (parameterPositive : 0 < parameterMargin)
    (distance qResidual firstError lastError unitResidual signedError : Rational)
    (distancePaid : distance ≤ valueMovementAllowance sourceAllowance slope residual parameterMargin)
    (qPaid : qResidual ≤ valueMovementAllowance sourceAllowance slope residual parameterMargin)
    (firstPaid : firstError ≤ valueMovementAllowance sourceAllowance slope residual parameterMargin)
    (lastPaid : lastError ≤ valueMovementAllowance sourceAllowance slope residual parameterMargin)
    (unitPaid : unitResidual ≤ valueMovementAllowance sourceAllowance slope residual parameterMargin)
    (signedPaid : signedError ≤ valueMovementAllowance sourceAllowance slope residual parameterMargin) :
    (128 * slope / parameterMargin) * (distance + qResidual) + 4 * slope * firstError +
      8 * slope * lastError + 2 * residual * unitResidual + 2 * signedError < sourceAllowance := by
  let allowance := valueMovementAllowance sourceAllowance slope residual parameterMargin
  have spatialNonnegative := Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct
      (Fraction.Cast.Order.natCast_pos_direct (n := 128) (by decide)).le slopeNonnegative) parameterPositive.le
  have spatial := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct distancePaid qPaid) spatialNonnegative
  have first := Arithmetic.mul_le_mul_of_nonneg_left_direct firstPaid
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) slopeNonnegative)
  have last := Arithmetic.mul_le_mul_of_nonneg_left_direct lastPaid
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 8) slopeNonnegative)
  have unit := Arithmetic.mul_le_mul_of_nonneg_left_direct unitPaid
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) residualNonnegative)
  have signed := Arithmetic.mul_le_mul_of_nonneg_left_direct signedPaid (by decide : (0 : Rational) ≤ 2)
  have combined := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct spatial first) last) unit) signed
  have scalar (slope residual margin allowance : Rational) :
      (128 * slope / margin) * (allowance + allowance) + 4 * slope * allowance +
        8 * slope * allowance + 2 * residual * allowance + 2 * allowance =
        valueMovementScale slope residual margin * allowance := by
    unfold valueMovementScale
    rewrite [Fraction.Field.div_eq_mul_inv_direct (128 * slope) margin,
      Fraction.Field.div_eq_mul_inv_direct (256 * slope) margin]
    ring1
  have budget := Field.mul_min_one_div_lt
    (valueMovementScale_nonnegative slopeNonnegative residualNonnegative parameterPositive) sourcePositive
  exact (combined.trans_eq (scalar slope residual parameterMargin allowance)).trans_lt budget

section MovementPayment

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace ComponentPoint

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat}

/-- The actual spatial and unit-residual coefficients with their nonnegativity witnesses. -/
@[expose] public def ValueMovementCoefficients :=
  {values : Rational × Rational // 0 ≤ values.1 ∧ 0 ≤ values.2}

/-- Form the original linear affine-value coefficients from supplied numerical parent values. -/
private def valueCoefficients (inverse unit reciprocal polynomial unitMargin : Rational)
    (inverseNonnegative : 0 ≤ inverse) (unitNonnegative : 0 ≤ unit)
    (reciprocalNonnegative : 0 ≤ reciprocal) (polynomialNonnegative : 0 ≤ polynomial)
    (unitPositive : 0 < unitMargin) : ValueMovementCoefficients := by
  let slope := 2 * (inverse * unit + 16 * reciprocal * polynomial / unitMargin)
  let residual := 32 * reciprocal / unitMargin
  have first := Arithmetic.mul_nonneg_direct inverseNonnegative unitNonnegative
  have second := Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct
        (Fraction.Cast.Order.natCast_pos_direct (n := 16) (by decide)).le reciprocalNonnegative)
      polynomialNonnegative) unitPositive.le
  have sum : 0 ≤ inverse * unit + 16 * reciprocal * polynomial / unitMargin :=
    (show (0 : Rational) = 0 + 0 by decide).trans_le (Arithmetic.add_le_add_direct first second)
  have spatialNonnegative := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) sum
  have residualNonnegative := Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct
      (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide)).le reciprocalNonnegative) unitPositive.le
  exact ⟨⟨slope, residual⟩, spatialNonnegative, residualNonnegative⟩

section NativeValues

variable (curve prepared charts rows retained)

/-- Compute the same-bank affine-value coefficients from the saved polynomial, unit preparation and q budget.

Every numerical parent is a supplied value. The actual unit component and
native position come from the retained observation; its input preparation
supplies the original derivative separation. No root, input or unit bank
is prepared by this scalar operation.
-/
public def prepareValueMovementCoefficients
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree) : ValueMovementCoefficients := by
  let position := anchor.position.val
  let unitCoordinates := charts.coordinates position.1
  let preparation := Inputs.preparation anchor.inputs position.1 position.2
  let lower := min 1 (budget.lower / 4)
  have lowerPositive : 0 < lower := Basic.lt_min (by decide)
    (Field.div_pos_direct budget.lower_positive (by decide))
  let inverseValue := inverseSlope unitCoordinates.box.normSqBound lower curve.infinityRootPower
  let unitBound := unitCoordinates.inverse.state.box.normSqBound
  let reciprocal := (lower ^ curve.infinityRootPower)⁻¹
  let polynomial := retained.polynomial.val
  let polynomialSlope := denseLipschitzBound
    polynomial unitCoordinates.box
  let unitMargin := preparation.sourceSeparation.val.margin
  exact valueCoefficients inverseValue unitBound reciprocal polynomialSlope unitMargin
    (inverseSlope_nonnegative unitCoordinates.box.normSqBound_nonneg lowerPositive curve.infinityRootPower)
    unitCoordinates.inverse.state.box.normSqBound_nonneg
    (Field.inv_pos_direct (Arithmetic.pow_pos_direct lowerPositive curve.infinityRootPower)).le
    (denseLipschitzBound_pos polynomial unitCoordinates.box).le
    preparation.sourceSeparation.val.margin_pos

/-- Compute one uniform allowance from the same original signed inverse source box.

The actual source inverse supplies its retained positive boundary bound.
The original power polynomial at zero computes the same slope on that box:
its radicand-independent slope law identifies the original source
polynomial without evaluating the curve again or constructing any root.
-/
public def prepareSourceAllowance
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets) :
    {value : Rational // 0 < value} := by
  let occurrence := saved.occurrences.get source
  let original := coordinates.inverse (occurrence.entry.1.sourceSheet occurrence.entry.2 sheet)
  let box := original.state.box
  let bound := original.state.localOwner.clearance.bound
  let reference := Purelib.Polynomial.Power.Gaussian.rootPolynomial 0 curve.rootDegree
  let slope := denseLipschitzBound reference box
  let allowance := (bound / 16) / slope
  have positive : 0 < allowance := Field.div_pos_direct
    (Field.div_pos_direct original.state.localOwner.clearance.positive (by decide))
    (denseLipschitzBound_pos reference box)
  exact ⟨allowance, positive⟩

end NativeValues

/-- The same prepared value coefficients, uniform source allowance and internally allocated tolerance.

The exact tuple retains each scalar preparation as a value with its
original producer identity. The positive tolerance is the original
capped inverse allocation; it is not an assumed native-index or analytic
agreement certificate.
-/
@[expose] public def NativePayment
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree) :=
  (values : {actual : ValueMovementCoefficients // actual =
    prepareValueMovementCoefficients curve prepared charts rows retained anchor degree budget}) ×
    (uniform : {actual : {value : Rational // 0 < value} // actual =
      prepareSourceAllowance curve prepared charts rows retained saved source coordinates sheet}) ×
      {value : Rational // value = valueMovementAllowance uniform.val.val values.val.val.1 values.val.val.2
        (Frame.Preparation.margin budget.lower) ∧ 0 < value}

section NativeProducer

variable (curve prepared charts rows retained)

/-- Retain one actual set of source/parameter movement scalars before the common word is chosen. -/
public def prepareNativePayment
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree) : NativePayment anchor degree budget := by
  let values := prepareValueMovementCoefficients curve prepared charts rows retained anchor degree budget
  let uniform := prepareSourceAllowance curve prepared charts rows retained saved source coordinates sheet
  let allowance := valueMovementAllowance uniform.val values.val.1 values.val.2 (Frame.Preparation.margin budget.lower)
  have positive : 0 < allowance := valueMovementAllowance_positive uniform.property
    values.property.1 values.property.2 (Frame.Preparation.margin_positive budget.lower_positive)
  exact ⟨⟨values, rfl⟩, ⟨uniform, rfl⟩, ⟨allowance, rfl, positive⟩⟩

end NativeProducer

namespace NativePayment

/-- Read the same internally computed positive movement tolerance without rerunning a scalar producer. -/
@[expose] public def allowance
    {anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩}
    {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    (paid : NativePayment anchor degree budget) : Rational := paid.2.2.val

/-- The stored common movement tolerance is positive. -/
public theorem allowance_positive
    {anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩}
    {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    (paid : NativePayment anchor degree budget) : 0 < paid.allowance := paid.2.2.property.2

/-- The same tolerance pays the retained uniform source allowance at its actual combined value cost. -/
public theorem allowance_paid
    {anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩}
    {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    (paid : NativePayment anchor degree budget) :
    valueMovementScale paid.1.val.val.1 paid.1.val.val.2 (Frame.Preparation.margin budget.lower) * paid.allowance <
      paid.2.1.val.val := by
  have retained := Field.mul_min_one_div_lt
    (valueMovementScale_nonnegative paid.1.val.property.1 paid.1.val.property.2
      (Frame.Preparation.margin_positive budget.lower_positive)) paid.2.1.val.property
  exact (congrArg (fun value : Rational =>
    valueMovementScale paid.1.val.val.1 paid.1.val.val.2 (Frame.Preparation.margin budget.lower) * value)
      paid.2.2.property.1).trans_lt retained

/-- The same selected q-depth pays Move and the allocated source-Y tolerance.

Only the original request's later-stage law and the defining minimum are
used. The complete target word may be chosen once at any later component
stage; no second depth selection or target list is introduced.
-/
private theorem request_bounds
    {anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩}
    {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    (paid : NativePayment anchor degree budget) (coefficient : Rational) (initial : Nat)
    (request : Search.Selection (coefficient * ((0 : Rational) - 1) ^ 2) initial
      (min budget.bound paid.allowance))
    (depth : Nat) (later : request.stage ≤ depth) :
    quarterRadius (coefficient * ((0 : Rational) - 1) ^ 2) depth < budget.bound ∧
      quarterRadius (coefficient * ((0 : Rational) - 1) ^ 2) depth < paid.allowance := by
  have accurate := request.later_accurate later
  exact ⟨accurate.trans_le (Basic.min_le_left _ _), accurate.trans_le (Basic.min_le_right _ _)⟩

/-- The stored spatial coefficient reads the same actual unit box, balanced polynomial and separation value. -/
public theorem spatial_eq
    {anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩}
    {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    (paid : @ComponentPoint.NativePayment sheets curve prepared charts coefficients rows start retained
      neighborhoods higher movementStart saved extra payment source coordinates sheet requested anchor degree budget) :
    let position : Position prepared.components.decomposition :=
    (ComponentPoint.position
      (sheets := sheets) (curve := curve) (prepared := prepared) (charts := charts)
      (coefficients := coefficients) (rows := rows) (start := start) (retained := retained)
      (neighborhoods := neighborhoods) (higher := higher) (movementStart := movementStart)
      (saved := saved) (extra := extra) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      (endpoint := ⟨0, by constructor <;> decide⟩) anchor).val
    let unit := charts.coordinates position.1
    let margin := (Inputs.preparation anchor.inputs position.1 position.2).sourceSeparation.val.margin
    let lower := min 1 (budget.lower / 4)
    paid.1.val.val.1 = 2 *
      (inverseSlope unit.box.normSqBound lower curve.infinityRootPower * unit.inverse.state.box.normSqBound +
        16 * (lower ^ curve.infinityRootPower)⁻¹ * denseLipschitzBound retained.polynomial.val unit.box / margin) := by
  have saved := congrArg (fun values : ValueMovementCoefficients => values.val.1) paid.1.property
  exact saved.trans (by rfl)

/-- The stored unit residual coefficient uses the same actual parameter floor and retained separation. -/
public theorem residual_eq
    {anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩}
    {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    (paid : NativePayment anchor degree budget) :
    let position : Position prepared.components.decomposition :=
    (ComponentPoint.position
      (sheets := sheets) (curve := curve) (prepared := prepared) (charts := charts)
      (coefficients := coefficients) (rows := rows) (start := start) (retained := retained)
      (neighborhoods := neighborhoods) (higher := higher) (movementStart := movementStart)
      (saved := saved) (extra := extra) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      (endpoint := ⟨0, by constructor <;> decide⟩) anchor).val
    let margin := (Inputs.preparation anchor.inputs position.1 position.2).sourceSeparation.val.margin
    let lower := min 1 (budget.lower / 4)
    paid.1.val.val.2 = 32 * (lower ^ curve.infinityRootPower)⁻¹ / margin := by
  have saved := congrArg (fun values : ValueMovementCoefficients => values.val.2) paid.1.property
  exact saved.trans (by rfl)

/-- The stored uniform allowance belongs to the original signed inverse source box and its fixed power slope. -/
public theorem uniform_eq
    {anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩}
    {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    (paid : NativePayment anchor degree budget) :
    let occurrence := saved.occurrences.get source
    let inverse := coordinates.inverse (occurrence.entry.1.sourceSheet occurrence.entry.2 sheet)
    let bound := inverse.state.localOwner.clearance.bound
    let slope := denseLipschitzBound (Power.Gaussian.rootPolynomial 0 curve.rootDegree) inverse.state.box
    paid.2.1.val.val = (bound / 16) / slope := by
  have saved := congrArg (fun values : {value : Rational // 0 < value} => values.val) paid.2.1.property
  exact saved.trans (by rfl)

end NativePayment

end ComponentPoint

end MovementPayment

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
