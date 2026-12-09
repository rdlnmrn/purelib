module

import Purelib.Algebra.Field.ExplicitField
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Transport.Channel
import Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Projection
public import Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Identity
import Purelib.Approximation.Gaussian.Sequence.Geometric.Channel.Approximation
import Purelib.Approximation.Gaussian.Sequence.Geometric.Channel.Arithmetic
import Purelib.Approximation.Gaussian.Sequence.Geometric.Channel.Reciprocal
import Purelib.Approximation.Gaussian.Geometric.Power
import Purelib.Approximation.Gaussian.Geometric.Tail

import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Curves.Superelliptic.Basic
public import Purelib.Curves.Superelliptic.Infinity.Coordinates
public import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
import Purelib.Polynomial.Dense.Gaussian.Roots.Linear
import Purelib.Polynomial.Dense.Gaussian.Roots.Linear.Coordinates
public import Purelib.Polynomial.Dense.Gaussian.Roots.Linear.Coordinates.Jet
import Purelib.Calculus.Secant.Gaussian.Arithmetic
import Purelib.Curves.Superelliptic.Charts.Infinity.Map
import Purelib.Curves.Superelliptic.Ramification.Linear
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Data.Rat.Fraction.Power.Order
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Riemann.Readings.PreparedObservationNeighborhoods
import Purelib.Approximation.Gaussian.Geometric.Reciprocal
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Approximation.Gaussian.Geometric.Equivalence
public import Purelib.Geometry.Rational.Box.Square.Collar
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.OneAdd
import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
import Purelib.RootIsolation.Track.Inverse.CoordinateSamples.Geometric
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Rat.Fraction
open Purelib.RootIsolation.Track

/-!
# Linear affine coordinates of the original infinity component images

The same actual component output supplies both its original named image and
its synchronized geometric channels. A global linear branch terminal acts
on that saved y channel; the original infinity equation identifies its x
channel without choosing another root owner or equating quotient readings.
-/

public section

namespace Purelib.Curves.Superelliptic

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Roots.Linear (RootData)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
open Branches.Neighborhoods (Progressive)
open Charts.Infinity
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

namespace Curve

/-- A retained linear coefficient table gives the actual reversed-power infinity evaluation. -/
theorem infinityPolynomial_eval_linear {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape)
    (data : RootData curve.polynomial) (basePower : Nat)
    (point : Gaussian.Basic.Canonical) :
    (curve.infinityPolynomial basePower).eval point = data.leading + data.trailing * point ^ basePower :=
  (curve.infinityPolynomial_eval basePower point).trans (data.reversed_eval (point ^ basePower))

end Curve

namespace Charts.Infinity.RootProducts.ComponentCoordinates

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve]
  {prepared : RootProducts curve}

/-- The retained source-target and component-parameter radii determine the common inverse budget. -/
@[expose] def inverseBudget (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) : Fraction.Rational :=
  min 1 (min ((charts.coordinates component).inverse.fibre.radius ^ 2) ((charts.coordinates component).radius ^ 2))

/-- The original coefficients and same inverse source box determine the inverse displacement scale. -/
@[expose] def inverseScale (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial) : Fraction.Rational :=
  Gaussian.Norm.Basic.normSq data.trailing +
    4 * Gaussian.Norm.Basic.normSq data.leading * Gaussian.Norm.Basic.normSq data.trailing +
      (charts.coordinates component).inverse.state.box.normSqBound + 1

/-- A positive common inverse budget is retained by the two original paid coordinate radii. -/
private theorem inverseBudget_positive (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) : 0 < charts.inverseBudget component :=
  Fraction.Order.Basic.lt_min (by decide)
    (Fraction.Order.Basic.lt_min
      (Order.Arithmetic.pow_pos_direct (charts.coordinates component).inverse.fibre.radius_positive 2)
      (Order.Arithmetic.pow_pos_direct (charts.coordinates component).radius_positive 2))

/-- Three nonnegative contributions are individually bounded by their total with one added. -/
private theorem scale_bounds (trailing factor box : Fraction.Rational)
    (trailingNonnegative : 0 ≤ trailing) (factorNonnegative : 0 ≤ factor) (boxNonnegative : 0 ≤ box) :
    let total := trailing + factor + box + 1
    0 ≤ total ∧ trailing ≤ total ∧ factor ≤ total ∧ box ≤ total := by
  have remainderNonnegative : 0 ≤ trailing + box + 1 :=
    Order.Arithmetic.add_le_add_direct
      (Order.Arithmetic.add_le_add_direct trailingNonnegative boxNonnegative)
      (by decide : (0 : Fraction.Rational) ≤ 1)
  have firstRemainder : 0 ≤ factor + box + 1 :=
    Order.Arithmetic.add_le_add_direct
      (Order.Arithmetic.add_le_add_direct factorNonnegative boxNonnegative)
      (by decide : (0 : Fraction.Rational) ≤ 1)
  have lastRemainder : 0 ≤ trailing + factor + 1 :=
    Order.Arithmetic.add_le_add_direct
      (Order.Arithmetic.add_le_add_direct trailingNonnegative factorNonnegative)
      (by decide : (0 : Fraction.Rational) ≤ 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Order.Arithmetic.add_le_add_direct trailingNonnegative firstRemainder).trans_eq (by ring1)
  · exact ((by ring1 : trailing = trailing + 0).trans_le
      (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) firstRemainder)).trans_eq (by ring1)
  · exact ((by ring1 : factor = factor + 0).trans_le
      (Order.Arithmetic.add_le_add_direct
        (Fraction.Order.Basic.le_refl _) remainderNonnegative)).trans_eq (by ring1)
  · exact ((by ring1 : box = box + 0).trans_le
      (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) lastRemainder)).trans_eq (by ring1)

/-- Each original displacement factor is bounded by the same retained combined scale.

The scale retains both linear coefficients and the original inverse-source
box bound. Its positive summands control each factor separately.
-/
private theorem inverseScale_bounds (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial) :
    let scale := charts.inverseScale component data
    0 ≤ scale ∧ Gaussian.Norm.Basic.normSq data.trailing ≤ scale ∧
      4 * Gaussian.Norm.Basic.normSq data.leading * Gaussian.Norm.Basic.normSq data.trailing ≤ scale ∧
        (charts.coordinates component).inverse.state.box.normSqBound ≤ scale := by
  let leading := Gaussian.Norm.Basic.normSq data.leading
  let trailing := Gaussian.Norm.Basic.normSq data.trailing
  let box := (charts.coordinates component).inverse.state.box
  have leadingNonnegative : 0 ≤ leading := Gaussian.Norm.Basic.normSq_nonneg data.leading
  have trailingNonnegative : 0 ≤ trailing := Gaussian.Norm.Basic.normSq_nonneg data.trailing
  have factorNonnegative : 0 ≤ 4 * leading * trailing :=
    Order.Arithmetic.mul_nonneg_direct
      (Order.Arithmetic.mul_nonneg_direct (by decide) leadingNonnegative) trailingNonnegative
  exact scale_bounds trailing (4 * leading * trailing) box.normSqBound
    trailingNonnegative factorNonnegative (Box.normSqBound_nonneg box)

/-- Compute a small reciprocal-sheet radius from the same original inverse and component values. -/
@[expose] def inverseRadius (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial) : Fraction.Rational :=
  min (1 / 2) (variationRadius (charts.inverseBudget component) (charts.inverseScale component data))

/-- The actual inverse radius is positive without an additional geometric certificate. -/
theorem inverseRadius_positive (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial) : 0 < charts.inverseRadius component data :=
  Fraction.Order.Basic.lt_min (by decide)
    (variationRadius_positive (charts.inverseBudget_positive component)
      (charts.inverseScale_bounds component data).1)

/-- The actual reciprocal-sheet domain is the original rational centered square. -/
@[expose] def inverseBox (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial) : Box :=
  Box.Square.Centered.BoxTransport.centeredBox 0 (charts.inverseRadius component data)
    (charts.inverseRadius_positive component data).le

/-- The automatically selected reciprocal-sheet square is proper. -/
theorem inverseBox_proper (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial) : (charts.inverseBox component data).Proper :=
  Box.Square.Centered.centeredSquare_proper 0 (charts.inverseRadius_positive component data)

/-- Every point in the actual inverse square pays each factor of the retained displacement scale.

The variation radius pays the combined scale before taking the unit-radius
minimum. All estimates concern the original input point and retained radii.
-/
private theorem inverseBox_payment (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial) (point : Gaussian.Basic.Canonical)
    (inside : (charts.inverseBox component data).Contains point) :
    Gaussian.Norm.Basic.normSq point ≤ 1 ∧
      ∀ factor : Fraction.Rational, 0 ≤ factor → factor ≤ charts.inverseScale component data →
        factor * Gaussian.Norm.Basic.normSq point ≤ charts.inverseBudget component / 4 := by
  let radius := charts.inverseRadius component data
  have radiusNonnegative : 0 ≤ radius := (charts.inverseRadius_positive component data).le
  have half : radius ≤ 1 / 2 := Fraction.Order.Basic.min_le_left _ _
  have distance := Box.Square.Centered.centeredSquare_normSq_sub_center_le 0 radiusNonnegative inside
  rw [Gaussian.Basic.sub_zero] at distance
  have radial : Gaussian.Norm.Basic.normSq point ≤ 2 * radius ^ 2 := distance
  have squared := Order.Arithmetic.pow_le_pow_direct radiusNonnegative half 2
  have unit : Gaussian.Norm.Basic.normSq point ≤ 1 := (radial.trans
    ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct squared (by decide)).trans_eq
      (by decide : 2 * (1 / 2 : Fraction.Rational) ^ 2 = 1 / 2))).trans (by decide)
  refine ⟨unit, ?_⟩
  intro factor factorNonnegative factorBound
  have enlarged : 2 * radius ^ 2 ≤ 8 * radius ^ 2 :=
    Order.Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide)
      (Order.Arithmetic.sq_nonneg_direct _)
  have small := variation_error_le_quarter (charts.inverseScale_bounds component data).1
    radiusNonnegative (Fraction.Order.Basic.min_le_right _ _)
  exact ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct radial factorNonnegative).trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct factorBound
      (Order.Arithmetic.mul_nonneg_direct (by decide)
        (Order.Arithmetic.sq_nonneg_direct _)))).trans
      ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct enlarged
        (charts.inverseScale_bounds component data).1).trans small)

/-- The common quarter budget is below both retained radius squares and the unit quarter.

Each estimate reads one factor of the defining minimum. Both original
coordinate regions therefore receive the same scalar payment.
-/
private theorem inverseBudget_quarter_bounds (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) :
    charts.inverseBudget component / 4 ≤ 1 / 4 ∧
      charts.inverseBudget component / 4 ≤ (charts.coordinates component).inverse.fibre.radius ^ 2 ∧
        charts.inverseBudget component / 4 ≤ (charts.coordinates component).radius ^ 2 := by
  have nonnegative := (charts.inverseBudget_positive component).le
  have quarter : charts.inverseBudget component / 4 ≤ charts.inverseBudget component := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    exact (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (by decide : (4 : Fraction.Rational)⁻¹ ≤ 1) nonnegative).trans_eq (Fraction.Field.mul_one_direct _)
  refine ⟨?_, ?_, ?_⟩
  · rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    exact Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Fraction.Order.Basic.min_le_left _ _) (by decide)
  · exact quarter.trans ((Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_left _ _))
  · exact quarter.trans ((Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_right _ _))

/-- The true rational inverse-unit displacement enters the SAME retained source-target square automatically.

The paid quarter disk bounds its actual denominator inverse and displaced
target. That scalar bound supplies containment in the original target box.
-/
theorem inverseTarget_inside (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial) (point : Gaussian.Basic.Canonical)
    (inside : (charts.inverseBox component data).Contains point) :
    (charts.coordinates component).inverse.fibre.box.Contains (data.inverseUnitTarget sheets point) := by
  have payment := charts.inverseBox_payment component data point inside
  have power := Fraction.Power.Order.pow_le_self_of_nonnegative_le_one
    (Gaussian.Norm.Basic.normSq_nonneg point) payment.1
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo)
  have scaledPower := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct power
    (Gaussian.Norm.Basic.normSq_nonneg data.trailing)
  have bounds := charts.inverseScale_bounds component data
  have small : Gaussian.Norm.Basic.normSq (data.trailing * point ^ sheets) ≤ 1 / 4 := by
    rw [Gaussian.Norm.Basic.normSq_mul, Gaussian.Power.normSq_pow]
    exact scaledPower.trans ((payment.2 _ (Gaussian.Norm.Basic.normSq_nonneg _) bounds.2.1).trans
      (charts.inverseBudget_quarter_bounds component).1)
  have factorNonnegative : 0 ≤ 4 * Gaussian.Norm.Basic.normSq data.leading *
      Gaussian.Norm.Basic.normSq data.trailing :=
    Order.Arithmetic.mul_nonneg_direct
      (Order.Arithmetic.mul_nonneg_direct (by decide) (Gaussian.Norm.Basic.normSq_nonneg _))
      (Gaussian.Norm.Basic.normSq_nonneg _)
  have displaced : Gaussian.Norm.Basic.normSq (data.inverseUnitTarget sheets point) ≤
      (charts.coordinates component).inverse.fibre.radius ^ 2 :=
    (data.inverseUnitTarget_normSq_le sheets point small).trans
    ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct power factorNonnegative).trans
      ((payment.2 _ factorNonnegative bounds.2.2.1).trans
        (charts.inverseBudget_quarter_bounds component).2.1))
  exact Box.Square.Centered.centeredBox_contains_of_normSq_sub_le
    (center := 0) (value := data.inverseUnitTarget sheets point)
    (radius := (charts.coordinates component).inverse.fibre.radius)
    (charts.coordinates component).inverse.fibre.radius_positive.le
    ((congrArg Gaussian.Norm.Basic.normSq (Gaussian.Basic.sub_zero
      (data.inverseUnitTarget sheets point))).trans_le displaced)

/-- Multiplying by any reading in the SAME inverse source enters the original component parameter square.

The original source box bounds the supplied unit reading. Its product with
the paid input fits the original component radius without an exact root equation.
-/
theorem inverseParameter_inside (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial) (point unit : Gaussian.Basic.Canonical)
    (inside : (charts.inverseBox component data).Contains point)
    (unitInside : (charts.coordinates component).inverse.state.box.Contains unit) :
    (charts.coordinates component).box.Contains (point * unit) := by
  have payment := charts.inverseBox_payment component data point inside
  have sourceBound : Gaussian.Norm.Basic.normSq unit ≤
      (charts.coordinates component).inverse.state.box.normSqBound := Box.normSq_le_normSqBound unitInside
  have bounds := charts.inverseScale_bounds component data
  have distance : Gaussian.Norm.Basic.normSq (point * unit) ≤ (charts.coordinates component).radius ^ 2 :=
    (Gaussian.Norm.Basic.normSq_mul point unit).trans_le
      ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct sourceBound
      (Gaussian.Norm.Basic.normSq_nonneg point)).trans
        ((Fraction.Field.mul_comm (Gaussian.Norm.Basic.normSq point)
          (charts.coordinates component).inverse.state.box.normSqBound).trans_le
            ((payment.2 _ (Box.normSqBound_nonneg _) bounds.2.2.2).trans
              (charts.inverseBudget_quarter_bounds component).2.2)))
  have centered : (Box.Square.Centered.BoxTransport.centeredBox 0 (charts.coordinates component).radius
      (charts.coordinates component).radius_positive.le).Contains (point * unit) :=
    Box.Square.Centered.centeredBox_contains_of_normSq_sub_le
      (center := 0) (value := point * unit) (radius := (charts.coordinates component).radius)
      (charts.coordinates component).radius_positive.le
      ((congrArg Gaussian.Norm.Basic.normSq (Gaussian.Basic.sub_zero (point * unit))).trans_le distance)
  have center : charts.site.val.center = 0 := congrArg
    Riemann.Readings.PreparedObservationNeighborhoods.ObservationNeighborhood.center charts.site.property
  exact Eq.mpr (congrArg (fun actual : Gaussian.Basic.Canonical =>
    (Box.Square.Centered.BoxTransport.centeredBox actual (charts.coordinates component).radius
      (charts.coordinates component).radius_positive.le).Contains (point * unit)) center) centered

/-- Every actual reciprocal-sheet input pays the original denominator quarter disk. -/
theorem inverse_displacement_small (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial) (point : Gaussian.Basic.Canonical)
    (inside : (charts.inverseBox component data).Contains point) :
    Gaussian.Norm.Basic.normSq (data.trailing * point ^ sheets) ≤ 1 / 4 := by
  have payment := charts.inverseBox_payment component data point inside
  have power := Fraction.Power.Order.pow_le_self_of_nonnegative_le_one
    (Gaussian.Norm.Basic.normSq_nonneg point) payment.1
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo)
  rw [Gaussian.Norm.Basic.normSq_mul, Gaussian.Power.normSq_pow]
  exact (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct power
    (Gaussian.Norm.Basic.normSq_nonneg data.trailing)).trans
      ((payment.2 _ (Gaussian.Norm.Basic.normSq_nonneg _) (charts.inverseScale_bounds component data).2.1).trans
        (charts.inverseBudget_quarter_bounds component).1)

/-- Construct the actual rational target stream once on the automatically paid original inverse square.

The input power, coefficient product, denominator, its derived candidate
apartness, reciprocal and final displacement are retained by the original
geometric arithmetic values. The result specifies their actual samples;
no root or inverse source is prepared by this arithmetic constructor.
-/
def inverseTarget (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial) (input : GeometricApproximation)
    (inside : ∀ index, (charts.inverseBox component data).Contains (input.sample index)) :
    {target : GeometricApproximation // ∀ index,
      target.sample index = data.inverseUnitTarget sheets (input.sample index)} := by
  let power := input.power sheets
  let product := (GeometricApproximation.exact data.trailing).mul power
  let denominator := (GeometricApproximation.exact 1).sub product
  have denominatorSample : ∀ index, denominator.sample index = 1 - data.trailing * input.sample index ^ sheets := by
    intro index
    change ((GeometricApproximation.exact 1).sub product).sample index = _
    rw [GeometricApproximation.sub_sample, GeometricApproximation.exact_sample,
      GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, input.power_sample]
  have denominatorLower : ∀ index, (1 / 4 : Fraction.Rational) ≤
      Gaussian.Norm.Basic.normSq (denominator.sample index) := by
    intro index
    rw [denominatorSample, Gaussian.Basic.sub_eq_add_neg]
    exact Gaussian.Norm.OneAdd.one_add_normSq_lower
      ((Gaussian.Norm.Basic.normSq_neg _).trans_le
        (charts.inverse_displacement_small component data (input.sample index) (inside index)))
  let apart := denominator.possibleApart (1 / 4) (by decide) denominatorLower
  let reciprocal := denominator.reciprocal apart
  let target := ((GeometricApproximation.exact data.leading).mul reciprocal).sub
    (GeometricApproximation.exact data.leading)
  refine ⟨target, ?_⟩
  intro index
  change (((GeometricApproximation.exact data.leading).mul reciprocal).sub
    (GeometricApproximation.exact data.leading)).sample index =
      data.leading * (1 - data.trailing * input.sample index ^ sheets)⁻¹ - data.leading
  rw [GeometricApproximation.sub_sample, GeometricApproximation.mul_sample,
    GeometricApproximation.exact_sample,
    denominator.reciprocal_sample_inv, denominatorSample]

/-- The same supplied target cache enters the original inverse source at every actual stage. -/
theorem inverseTarget_samples_inside (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial) (input : GeometricApproximation)
    (inside : ∀ index, (charts.inverseBox component data).Contains (input.sample index))
    (target : {value : GeometricApproximation // ∀ index,
      value.sample index = data.inverseUnitTarget sheets (input.sample index)}) (index : Nat) :
    (charts.coordinates component).inverse.fibre.box.Contains (target.val.sample index) :=
  Eq.mpr (congrArg (charts.coordinates component).inverse.fibre.box.Contains (target.property index))
    (charts.inverseTarget_inside component data (input.sample index) (inside index))

/-- The actual target, original inverse sample family and its same retained geometric unit output.

The tuple retains the target's defining equality and the original sample
family over that target. Its geometric output is stored with its readback.
-/
@[expose] def InverseSource (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial) (input : GeometricApproximation)
    (inside : ∀ index, (charts.inverseBox component data).Contains (input.sample index)) : Type 1 :=
  (target : {value : GeometricApproximation // ∀ index,
    value.sample index = data.inverseUnitTarget sheets (input.sample index)}) ×
      (original : Inverse.Neighborhood.CoordinateSamples (charts.coordinates component).inverse target.val
        (charts.inverseTarget_samples_inside component data input inside target)) ×
          {unit : GeometricApproximation // unit = original.geometric}

namespace InverseSource

variable {charts : ComponentCoordinates prepared} {component : Fin prepared.components.components.length}
  {data : RootData curve.polynomial} {input : GeometricApproximation}
  {inside : ∀ index, (charts.inverseBox component data).Contains (input.sample index)}

/-- Read the same original inverse-target stream. -/
@[expose] def target (source : InverseSource charts component data input inside) : GeometricApproximation :=
  source.1.val

/-- Read the actual original inverse sample family over that same saved target. -/
@[expose] def original (source : InverseSource charts component data input inside) :
    Inverse.Neighborhood.CoordinateSamples (charts.coordinates component).inverse source.target
      (charts.inverseTarget_samples_inside component data input inside source.1) := source.2.1

/-- Read the same saved inverse unit output without reconstructing its geometric bounds. -/
@[expose] def unit (source : InverseSource charts component data input inside) : GeometricApproximation :=
  source.2.2.val

/-- Every target reading is the actual rational displaced radicand at that same input stage. -/
theorem target_sample (source : InverseSource charts component data input inside) (index : Nat) :
    source.target.sample index = data.inverseUnitTarget sheets (input.sample index) := source.1.property index

/-- The saved unit is the exact original output cache of the retained inverse sample family. -/
theorem unit_eq (source : InverseSource charts component data input inside) : source.unit = source.original.geometric :=
  source.2.2.property

/-- Every retained unit reading belongs to the same original paid inverse source. -/
theorem unit_inside (source : InverseSource charts component data input inside) (index : Nat) :
    (charts.coordinates component).inverse.state.box.Contains (source.unit.sample index) :=
  Eq.mpr (congrArg (fun output : GeometricApproximation =>
    (charts.coordinates component).inverse.state.box.Contains (output.sample index)) source.unit_eq)
      (source.original.geometric_inside index)

/-- Construct one target cache and one original inverse family, retaining their same output once.

The input readings lie in the computed inverse box. Their displaced target
is passed as a value to the original coordinate-sample family; its geometric
output is retained with the exact defining equality to that same family.
-/
def prepare (charts : ComponentCoordinates prepared) (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial) (input : GeometricApproximation)
    (inside : ∀ index, (charts.inverseBox component data).Contains (input.sample index)) :
    InverseSource charts component data input inside :=
  let target := charts.inverseTarget component data input inside
  let original := Inverse.Neighborhood.CoordinateSamples.ofInput (charts.coordinates component).inverse target.val
    (charts.inverseTarget_samples_inside component data input inside target)
  let unit := original.geometric
  ⟨target, original, ⟨unit, rfl⟩⟩

/-- Each original inverse reading pays the complete actual leading-root displacement residual.

The residual uses the saved target and actual unit reading at the supplied
stage. Scalar origin and coefficient laws preserve the original inverse payment.
-/
theorem unit_residual (source : InverseSource charts component data input inside) (index : Nat) :
    Gaussian.Norm.Basic.normSq (source.unit.sample index ^ sheets - data.leading - source.target.sample index) ≤
      quarterRadius 1 index := by
  have original := (source.original index).reading_residual
  change Gaussian.Norm.Basic.normSq
    ((Power.Gaussian.rootPolynomial
      ((curve.infinityPolynomial curve.infinityBasePower).eval charts.site.val.center) curve.rootDegree).eval
      (source.original.geometric.sample index) - source.target.sample index) ≤
        quarterRadius 1 index at original
  have sample := congrArg (fun value : GeometricApproximation => value.sample index) source.unit_eq.symm
  have retained := Eq.mp (congrArg (fun value : Gaussian.Basic.Canonical => Gaussian.Norm.Basic.normSq
    ((Power.Gaussian.rootPolynomial
      ((curve.infinityPolynomial curve.infinityBasePower).eval charts.site.val.center) curve.rootDegree).eval value -
        source.target.sample index) ≤ quarterRadius 1 index) sample) original
  rw [Power.Gaussian.rootPolynomial_eval] at retained
  have atOrigin := (origin_value curve charts.site).trans data.leadingCoeff_eq
  exact Eq.mp (congrArg (fun value : Gaussian.Basic.Canonical => Gaussian.Norm.Basic.normSq
    (source.unit.sample index ^ sheets - value - source.target.sample index) ≤
      quarterRadius 1 index) atOrigin) retained

/-- The actual derivative margin gives a positive all-stage unit lower bound on the SAME inverse output.

The source derivative factors as the sheet count times a unit power. The
positive derivative margin bounds its unit quadrance below, including readings
whose quadrance exceeds one.
-/
def unitPossibleApart (source : InverseSource charts component data input inside) :
    Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation source.unit.toApproximation).name.process := by
  let coefficient : Fraction.Rational := (sheets : Fraction.Rational) ^ 2
  let margin := (charts.realization component).val.2.2.sourceSeparation.margin
  have coefficientPositive : 0 < coefficient := Order.Arithmetic.pow_pos_direct
    (Fraction.Cast.Order.natCast_pos_direct
      (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo)) 2
  have marginPositive : 0 < margin := (charts.realization component).val.2.2.sourceSeparation.margin_pos
  let lower := min 1 (margin / coefficient)
  have lowerPositive : 0 < lower := Fraction.Order.Basic.lt_min (by decide)
    (Fraction.Order.Field.div_pos_direct marginPositive coefficientPositive)
  refine source.unit.possibleApart lower lowerPositive ?_
  intro index
  have original := (source.original index).reading_derivative_lower
  change margin ≤ Gaussian.Norm.Basic.normSq
    ((Dense.Gaussian.GCD.derivative
      (Power.Gaussian.rootPolynomial
        ((curve.infinityPolynomial curve.infinityBasePower).eval charts.site.val.center) curve.rootDegree)).eval
      (source.original.geometric.sample index)) at original
  have sample := congrArg (fun value : GeometricApproximation => value.sample index) source.unit_eq.symm
  have derivative := Eq.mp (congrArg (fun value : Gaussian.Basic.Canonical => margin ≤ Gaussian.Norm.Basic.normSq
    ((Dense.Gaussian.GCD.derivative
      (Power.Gaussian.rootPolynomial
        ((curve.infinityPolynomial curve.infinityBasePower).eval charts.site.val.center) curve.rootDegree)).eval value))
      sample) original
  rw [Power.Gaussian.derivative_eval, Gaussian.Norm.Basic.normSq_mul, Gaussian.Power.normSq_pow,
    Gaussian.Cast.natCast_normSq] at derivative
  by_cases atMostOne : Gaussian.Norm.Basic.normSq (source.unit.sample index) ≤ 1
  · have positive : 0 < sheets - 1 := by have bound := curve.sheetsAtLeastTwo; omega0
    have power := Fraction.Power.Order.pow_le_self_of_nonnegative_le_one
      (Gaussian.Norm.Basic.normSq_nonneg _) atMostOne positive
    have bounded : margin ≤ Gaussian.Norm.Basic.normSq (source.unit.sample index) * coefficient :=
      (derivative.trans (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        power coefficientPositive.le)).trans_eq
        (Fraction.Field.mul_comm _ _)
    exact (Fraction.Order.Basic.min_le_right _ _).trans
      ((Fraction.Order.Field.div_le_iff_pos coefficientPositive).mpr bounded)
  · exact (Fraction.Order.Basic.min_le_left _ _).trans
      (Order.Arithmetic.lt_of_not_ge_direct atMostOne).le

end InverseSource

/-- The exact product parameter from one retained inverse source enters the SAME original component region. -/
theorem inverseParameter_samples_inside (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial) (input : GeometricApproximation)
    (inside : ∀ index, (charts.inverseBox component data).Contains (input.sample index))
    (source : InverseSource charts component data input inside)
    (parameter : {value : GeometricApproximation // value = input.mul source.unit}) (index : Nat) :
    (charts.coordinates component).box.Contains (parameter.val.sample index) := by
  have sample := (congrArg (fun value : GeometricApproximation => value.sample index) parameter.property).trans
    (input.mul_sample source.unit index)
  exact Eq.mpr (congrArg (charts.coordinates component).box.Contains sample)
    (charts.inverseParameter_inside component data (input.sample index) (source.unit.sample index)
      (inside index) (source.unit_inside index))

/-- The same saved product parameter, actual component-return family and its retained output. -/
@[expose] def InverseReturn (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial) (input : GeometricApproximation)
    (inside : ∀ index, (charts.inverseBox component data).Contains (input.sample index))
    (source : InverseSource charts component data input inside) : Type 1 :=
  (parameter : {value : GeometricApproximation // value = input.mul source.unit}) ×
    (returned : (charts.coordinates component).Progressive parameter.val
      (charts.inverseParameter_samples_inside component data input inside source parameter)) ×
        {unit : GeometricApproximation // unit = returned.geometric}

/-- The original inverse source and its same-component return at the saved product parameter. -/
@[expose] def InverseSamples (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial) (input : GeometricApproximation)
    (inside : ∀ index, (charts.inverseBox component data).Contains (input.sample index)) : Type 1 :=
  (source : InverseSource charts component data input inside) × InverseReturn charts component data input inside source

/-- Prepare one original inverse family and its actual same-source component return without rebuilding either bank.

The product parameter and displaced return target are materialized before
the return callback. Both families consume their saved target programs and
retain the original finite inverse procedure at each requested stage.
-/
def prepareInverse (charts : ComponentCoordinates prepared) (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial) (input : GeometricApproximation)
    (inside : ∀ index, (charts.inverseBox component data).Contains (input.sample index)) :
    InverseSamples charts component data input inside :=
  let source := InverseSource.prepare charts component data input inside
  let parameter := input.mul source.unit
  let parameterCache : {value : GeometricApproximation // value = input.mul source.unit} := ⟨parameter, rfl⟩
  let coordinates := charts.coordinates component
  let delta := coordinates.parameterDelta parameter
  let returned := Inverse.Neighborhood.CoordinateSamples.ofInput coordinates.inverse delta
    (coordinates.parameterDelta_inside parameter
      (charts.inverseParameter_samples_inside component data input inside source parameterCache))
  let unit := returned.geometric
  ⟨source, parameterCache, returned, ⟨unit, rfl⟩⟩

namespace InverseSamples

variable {charts : ComponentCoordinates prepared} {component : Fin prepared.components.components.length}
  {data : RootData curve.polynomial} {input : GeometricApproximation}
  {inside : ∀ index, (charts.inverseBox component data).Contains (input.sample index)}

/-- Read the same original inverse source stage. -/
@[expose] def source (samples : InverseSamples charts component data input inside) := samples.1

/-- Read the same saved product parameter, without constructing a second multiplication program. -/
@[expose] def parameter (samples : InverseSamples charts component data input inside) : GeometricApproximation :=
  samples.2.1.val

/-- Read the actual original component-return family at the same saved product parameter. -/
@[expose] def returned (samples : InverseSamples charts component data input inside) := samples.2.2.1

/-- Read the same saved component-return output. -/
@[expose] def unit (samples : InverseSamples charts component data input inside) : GeometricApproximation :=
  samples.2.2.2.val

/-- Every product-parameter reading is the exact product of the same input and inverse-unit readings. -/
theorem parameter_sample (samples : InverseSamples charts component data input inside) (index : Nat) :
    samples.parameter.sample index = input.sample index * samples.source.unit.sample index :=
  (congrArg (fun value : GeometricApproximation => value.sample index) samples.2.1.property).trans
    (input.mul_sample samples.source.unit index)

/-- The same saved return output has its exact original geometric cache identity. -/
theorem unit_eq (samples : InverseSamples charts component data input inside) :
    samples.unit = samples.returned.geometric := samples.2.2.2.property

/-- The product parameter inherits positive candidate floors of the SAME input and inverse unit. -/
def parameterPossibleApart (samples : InverseSamples charts component data input inside)
    (inputApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (unitApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation samples.source.unit.toApproximation).name.process) :
    Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation samples.parameter.toApproximation).name.process :=
  samples.parameter.possibleApart (inputApart.lowerSq * unitApart.lowerSq)
    (Order.Arithmetic.mul_pos_direct inputApart.positive unitApart.positive) (by
      intro index
      rw [samples.parameter_sample, Gaussian.Norm.Basic.normSq_mul]
      exact Order.Arithmetic.mul_le_mul_direct (input.sample_lower inputApart index)
        (samples.source.unit.sample_lower unitApart index) unitApart.positive.le (Gaussian.Norm.Basic.normSq_nonneg _))

/-- The true inverse target agrees with the original return target on their same retained source.

The original source residual is retained in full. Multiplication by the
actual quarter-disk coefficient bounds the difference of the two original
target streams at their synchronized observations, then the geometric
comparison supplies independent later-stage payments.
-/
def targets_equivalent (samples : InverseSamples charts component data input inside)
    (degree : curve.polynomial.natDegree = 1) :
    Equivalence.Equivalent samples.source.target.toApproximation
      ((charts.coordinates component).parameterDelta samples.parameter).toApproximation := by
  apply samples.source.target.equivalent_of_residual ((charts.coordinates component).parameterDelta samples.parameter)
    1 (by decide)
  intro index
  have atOrigin := (origin_value curve charts.site).trans data.leadingCoeff_eq
  have evaluated := ((curve.infinityPolynomial_eval_linear data curve.infinityBasePower
    (samples.parameter.sample index)).trans
      (congrArg (fun exponent : Nat =>
        data.leading + data.trailing * samples.parameter.sample index ^ exponent)
        (curve.infinityBasePower_eq_of_degree_one degree))).trans
          (congrArg (fun parameter : Gaussian.Basic.Canonical =>
            data.leading + data.trailing * parameter ^ sheets) (samples.parameter_sample index))
  have targetSample : ((charts.coordinates component).parameterDelta samples.parameter).sample index =
      data.trailing * (input.sample index * samples.source.unit.sample index) ^ sheets :=
    ((charts.coordinates component).parameterDelta_sample samples.parameter index).trans
      ((congrArg₂ (fun first last : Gaussian.Basic.Canonical => first - last) evaluated atOrigin).trans (by ring1))
  have nonzero := data.inverseUnitDenominator_ne_zero sheets (input.sample index)
    (charts.inverse_displacement_small component data (input.sample index) (inside index))
  have factor := data.inverseUnitTarget_sub_parameter sheets (input.sample index)
    (samples.source.unit.sample index) nonzero
  have difference : samples.source.target.sample index -
      ((charts.coordinates component).parameterDelta samples.parameter).sample index =
        -(data.trailing * input.sample index ^ sheets) *
          (samples.source.unit.sample index ^ sheets - data.leading - samples.source.target.sample index) := by
    rw [targetSample, samples.source.target_sample]
    exact factor
  rw [difference, Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_neg]
  have small := charts.inverse_displacement_small component data (input.sample index) (inside index)
  have bounded : Gaussian.Norm.Basic.normSq (data.trailing * input.sample index ^ sheets) ≤ 1 :=
    small.trans (by decide)
  exact (Order.Arithmetic.mul_le_mul_direct bounded (samples.source.unit_residual index)
    (Gaussian.Norm.Basic.normSq_nonneg _) (by decide)).trans_eq (Fraction.Field.one_mul _)

/-- Both actual inverse families agree using the SAME inverse source and their supplied saved outputs. -/
def units_equivalent (samples : InverseSamples charts component data input inside)
    (degree : curve.polynomial.natDegree = 1) :
    NamedEquivalent samples.source.unit.toApproximation.toNamed samples.unit.toApproximation.toNamed :=
  Inverse.Neighborhood.CoordinateSamples.equivalent_of_inputs samples.source.original samples.returned
    (samples.targets_equivalent degree) (outputs := ⟨samples.source.2.2, samples.2.2.2⟩)

/-- Equivalent actual inverse-target streams compare both supplied original inverse outputs.

Both displaced target programs and inverse families are already retained
values. The original inverse comparison consumes their same saved source
outputs, and the two existing return comparisons retain the original
request budgets and independent residual-floor searches. No congruence
of an arbitrary reciprocal-coordinate input is assumed.
-/
def equivalent_of_inputs {otherInput : GeometricApproximation}
    {otherInside : ∀ index, (charts.inverseBox component data).Contains (otherInput.sample index)}
    (first : InverseSamples charts component data input inside)
    (second : InverseSamples charts component data otherInput otherInside)
    (degree : curve.polynomial.natDegree = 1)
    (equivalent : Equivalent first.source.target.toApproximation second.source.target.toApproximation) :
    NamedEquivalent first.source.unit.toApproximation.toNamed second.source.unit.toApproximation.toNamed ×
      NamedEquivalent first.unit.toApproximation.toNamed second.unit.toApproximation.toNamed :=
  let sourceComparison := Inverse.Neighborhood.CoordinateSamples.equivalent_of_inputs
    first.source.original second.source.original equivalent (outputs := ⟨first.source.2.2, second.source.2.2⟩)
  let firstReturn := first.units_equivalent degree
  let secondReturn := second.units_equivalent degree
  ⟨sourceComparison, firstReturn.symm.trans (sourceComparison.trans secondReturn)⟩

/-- Equal retained reciprocal-input samples compare the original inverse units and actual parameter products.

Both inverse families and their source outputs remain supplied values.
The source comparison runs once, its original return comparisons are kept,
and the same source-unit comparison feeds the two actual saved parameter
products. Zero reciprocal inputs require no affine-image apartness.
-/
def equivalent_of_samples (firstInput secondInput : GeometricApproximation)
    {firstInside : ∀ index, (charts.inverseBox component data).Contains (firstInput.sample index)}
    {secondInside : ∀ index, (charts.inverseBox component data).Contains (secondInput.sample index)}
    (first : InverseSamples charts component data firstInput firstInside)
    (second : InverseSamples charts component data secondInput secondInside)
    (degree : curve.polynomial.natDegree = 1)
    (same : ∀ stage, firstInput.sample stage = secondInput.sample stage) :
    NamedEquivalent first.source.unit.toApproximation.toNamed second.source.unit.toApproximation.toNamed ×
    NamedEquivalent first.unit.toApproximation.toNamed second.unit.toApproximation.toNamed ×
    NamedEquivalent first.parameter.toApproximation.toNamed second.parameter.toApproximation.toNamed := by
  let firstSource := first.source
  let secondSource := second.source
  have targets : Equivalent firstSource.target.toApproximation secondSource.target.toApproximation :=
    Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _ (by
      intro stage
      change firstSource.target.sample stage = secondSource.target.sample stage
      exact (firstSource.target_sample stage).trans
        ((congrArg (data.inverseUnitTarget sheets) (same stage)).trans
          (secondSource.target_sample stage).symm))
  let comparisons := first.equivalent_of_inputs second degree targets
  have firstProduct (stage : Nat) : first.parameter.toApproximation.sample stage =
      firstSource.unit.toApproximation.sample stage * firstInput.toApproximation.sample stage :=
    (first.parameter_sample stage).trans (Gaussian.Basic.mul_comm _ _)
  have secondProduct (stage : Nat) : second.parameter.toApproximation.sample stage =
      secondSource.unit.toApproximation.sample stage * firstInput.toApproximation.sample stage :=
    (second.parameter_sample stage).trans
      ((congrArg (fun point : Gaussian.Basic.Canonical => point * secondSource.unit.sample stage)
        (same stage).symm).trans (Gaussian.Basic.mul_comm _ _))
  let parameters := Name.Coherent.Arithmetic.Product.Congruence.pointwiseMul_respects
    firstSource.unit.toApproximation secondSource.unit.toApproximation firstInput.toApproximation
    first.parameter.toApproximation second.parameter.toApproximation comparisons.1 firstProduct secondProduct
  exact ⟨comparisons.1, comparisons.2, parameters⟩

/-- Zero reciprocal-input readings give zero in the same saved component parameter.

Only the original scalar product readback is used. The input, inverse unit
and returned sample families remain supplied retained values, including
when their clocks and paid inverse stages differ.
-/
theorem parameter_zero (samples : InverseSamples charts component data input inside)
    (zero : ∀ stage, input.sample stage = 0) (stage : Nat) : samples.parameter.sample stage = 0 := by
  rw [samples.parameter_sample stage, zero stage, Gaussian.Basic.zero_mul]

/-- A zero reciprocal input returns the actual saved origin unit in the same component.

The saved product parameter has zero samples, so its displaced polynomial
values agree with the original center stream. The inverse comparison uses
both actual cache families and their saved geometric outputs; no root-power
identity is used to select a different leading-root occurrence.
-/
def origin_equivalent (samples : InverseSamples charts component data input inside)
    (zero : ∀ stage, input.sample stage = 0) :
    NamedEquivalent (CoherentNamed.ofApproximation samples.unit.toApproximation).name
      (charts.origin component).value.name := by
  have center : charts.site.val.center = 0 :=
    congrArg ObservationNeighborhood.center charts.site.property
  have parameters (stage : Nat) : samples.parameter.sample stage =
      (GeometricApproximation.exact charts.site.val.center).sample stage :=
    (samples.parameter_zero zero stage).trans
      ((GeometricApproximation.exact_sample charts.site.val.center stage).trans center).symm
  have displaced : Equivalent
      ((charts.coordinates component).parameterDelta samples.parameter).toApproximation
      ((charts.coordinates component).parameterDelta
        (GeometricApproximation.exact charts.site.val.center)).toApproximation := by
    apply Sequence.Equivalence.approximationEquivalentOfSamplesEq
    intro stage
    change ((charts.coordinates component).parameterDelta samples.parameter).sample stage =
      ((charts.coordinates component).parameterDelta
        (GeometricApproximation.exact charts.site.val.center)).sample stage
    exact ((charts.coordinates component).parameterDelta_sample samples.parameter stage).trans
      ((congrArg (fun point : Gaussian.Basic.Canonical =>
        (curve.infinityPolynomial curve.infinityBasePower).eval point -
          (curve.infinityPolynomial curve.infinityBasePower).eval charts.site.val.center)
            (parameters stage)).trans
        ((charts.coordinates component).parameterDelta_sample
          (GeometricApproximation.exact charts.site.val.center) stage).symm)
  exact Inverse.Neighborhood.CoordinateSamples.equivalent_of_inputs
    samples.returned (charts.origin component) displaced
    (outputs := ⟨samples.2.2.2, ⟨(charts.origin component).geometric, rfl⟩⟩)

/-- The retained linear inverse-source unit agrees with that same original origin at the apex.

The existing same-source return comparison is composed with the actual
zero-parameter origin comparison. Both original unit outputs and all
independent comparison requests are retained in this branch agreement.
-/
def source_origin_equivalent (samples : InverseSamples charts component data input inside)
    (degree : curve.polynomial.natDegree = 1) (zero : ∀ stage, input.sample stage = 0) :
    NamedEquivalent samples.source.unit.toApproximation.toNamed (charts.origin component).value.name :=
  (samples.units_equivalent degree).trans (samples.origin_equivalent zero)

end InverseSamples

/-- The original four-strip collar inside the automatically paid reciprocal-sheet square. -/
@[expose] def inverseCollar (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial) : Box.Square.Collar :=
  { radius := charts.inverseRadius component data / 2
    outerRadius := charts.inverseRadius component data
    positive := Fraction.Order.Field.div_pos_direct (charts.inverseRadius_positive component data) (by decide)
    small := by
      apply (Fraction.Order.Field.div_lt_iff_pos (by decide : (0 : Fraction.Rational) < 2)).mpr
      calc
        charts.inverseRadius component data = charts.inverseRadius component data * 1 :=
          (Fraction.Field.mul_one_direct _).symm
        _ < charts.inverseRadius component data * 2 := Order.Arithmetic.mul_lt_mul_of_pos_left_direct
          (charts.inverseRadius_positive component data) (by decide) }

/-- Every point in each SAME retained collar strip enters the original paid reciprocal-sheet domain.

Each strip lies in the collar's original outer square. Its retained radius
is the inverse-box radius, so no additional containment witness is needed.
-/
theorem inverseCollar_inside (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial)
    (collar : {value : Box.Square.Collar // value = charts.inverseCollar component data})
    (strip : Fin 4) (point : Gaussian.Basic.Canonical) (inside : (collar.val.box strip).Contains point) :
    (charts.inverseBox component data).Contains point := by
  have outer := (collar.val.refines_outer strip).contains inside
  have scalar := Eq.mp (congrArg (fun actual : Box.Square.Collar => actual.outerBox.Contains point)
    collar.property) outer
  change -(charts.inverseRadius component data) ≤ point.re ∧ point.re ≤ charts.inverseRadius component data ∧
    -(charts.inverseRadius component data) ≤ point.im ∧ point.im ≤ charts.inverseRadius component data at scalar
  change 0 - charts.inverseRadius component data ≤ point.re ∧ point.re ≤ 0 + charts.inverseRadius component data ∧
    0 - charts.inverseRadius component data ≤ point.im ∧ point.im ≤ 0 + charts.inverseRadius component data
  have lower : 0 - charts.inverseRadius component data = -(charts.inverseRadius component data) := by ring1
  rewrite [lower, Fraction.Field.zero_add]
  exact scalar

set_option genInjectivity false in
/-- The actual original collar input floor, inverse caches and both same-program product floors.

The supplied collar is retained original geometry. Its strip containment
provides input apartness and the automatically paid inverse domain; both
unit and product floors are derived internally from the saved programs.
-/
structure CollarInverse (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial)
    (collar : {value : Box.Square.Collar // value = charts.inverseCollar component data}) (strip : Fin 4)
    (input : GeometricApproximation)
    (inside : ∀ index, (collar.val.box strip).Contains (input.sample index)) : Type 1 where
  /-- The internally derived candidate floor of the same original collar input. -/
  inputApart : Process.Apart.Possible.PossibleApart
    (CoherentNamed.ofApproximation input.toApproximation).name.process
  /-- The same complete original inverse and component-return cache values. -/
  inverse : InverseSamples charts component data input
    (fun index => charts.inverseCollar_inside component data collar strip (input.sample index) (inside index))
  /-- The internally derived all-stage unit floor. -/
  unitApart : Process.Apart.Possible.PossibleApart
    (CoherentNamed.ofApproximation inverse.source.unit.toApproximation).name.process
  /-- The internally derived candidate floor of the same product parameter. -/
  parameterApart : Process.Apart.Possible.PossibleApart
    (CoherentNamed.ofApproximation inverse.parameter.toApproximation).name.process

/-- Prepare the actual inverse and its division-safe product on one SAME saved original collar strip.

Strip containment supplies the input domain internally. The strip's input
floor and the source derivative margin give apartness of the same product
parameter retained by the inverse preparation.
-/
def prepareCollarInverse (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial)
    (collar : {value : Box.Square.Collar // value = charts.inverseCollar component data}) (strip : Fin 4)
    (input : GeometricApproximation) (inside : ∀ index, (collar.val.box strip).Contains (input.sample index)) :
    CollarInverse charts component data collar strip input inside :=
  let inputApart := input.possibleApart (collar.val.neck ^ 2)
    (Order.Arithmetic.pow_pos_direct collar.val.neck_positive 2)
    (fun index => collar.val.parameter_lower strip (inside index))
  let inverse := charts.prepareInverse component data input
    (fun index => charts.inverseCollar_inside component data collar strip (input.sample index) (inside index))
  let unitApart := inverse.source.unitPossibleApart
  let parameterApart := inverse.parameterPossibleApart inputApart unitApart
  { inputApart := inputApart
    inverse := inverse
    unitApart := unitApart
    parameterApart := parameterApart }

/-- The same original image, its synchronized channels and the global terminal on its saved y channel.

Each actual named and geometric image is retained as a value with its
original defining readback. The terminal contains its one saved y-power
and affine output, with no branch coordinate-box restriction.
-/
@[expose] def TerminalSamples (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial) (center : Gaussian.Basic.Canonical)
    (input : GeometricApproximation)
    {inside : ∀ index, (charts.coordinates component).box.Contains (input.sample index)}
    (output : (charts.coordinates component).Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    Type 1 :=
  {value : CoherentNamed × CoherentNamed // value = charts.image component input output apart} ×
    {value : GeometricApproximation // value = progressiveBaseSamples curve input apart} ×
    ((sheet : {value : GeometricApproximation // value = valueSamples curve input apart output.geometric}) ×
      Progressive.Terminal data center sheets sheet.val)

/-- Prepare the original component image and its global linear terminal, retaining each actual cache once.

The paired image and synchronized geometric channels use the supplied
division-safe parameter and original component output. The global terminal
acts on that saved geometric value channel.
-/
def prepareTerminal (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    (data : RootData curve.polynomial) (center : Gaussian.Basic.Canonical)
    (input : GeometricApproximation)
    {inside : ∀ index, (charts.coordinates component).box.Contains (input.sample index)}
    (output : (charts.coordinates component).Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    TerminalSamples charts component data center input output apart :=
  let image := charts.image component input output apart
  let base := progressiveBaseSamples curve input apart
  let sheet := valueSamples curve input apart output.geometric
  let terminal := Progressive.Terminal.ofInput data center sheets sheet
  ⟨⟨image, rfl⟩, ⟨base, rfl⟩, ⟨sheet, rfl⟩, terminal⟩

namespace TerminalSamples

variable {charts : ComponentCoordinates prepared} {component : Fin prepared.components.components.length}
  {data : RootData curve.polynomial} {center : Gaussian.Basic.Canonical}
  {input : GeometricApproximation}
  {inside : ∀ index, (charts.coordinates component).box.Contains (input.sample index)}
  {output : (charts.coordinates component).Progressive input inside}
  {apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process}

/-- Read the original retained paired infinity image without preparing its names again. -/
@[expose] def image (samples : TerminalSamples charts component data center input output apart) :
    CoherentNamed × CoherentNamed :=
  samples.1.val

/-- The retained paired names are the original component image. -/
theorem image_eq (samples : TerminalSamples charts component data center input output apart) :
    samples.image = charts.image component input output apart :=
  samples.1.property

/-- Read the same actual reciprocal-power base stream. -/
@[expose] def base (samples : TerminalSamples charts component data center input output apart) :
    GeometricApproximation :=
  samples.2.1.val

/-- The retained base stream is the original reciprocal-power base program. -/
theorem base_eq (samples : TerminalSamples charts component data center input output apart) :
    samples.base = progressiveBaseSamples curve input apart :=
  samples.2.1.property

/-- Read the same actual scaled unit-output stream. -/
@[expose] def sheet (samples : TerminalSamples charts component data center input output apart) :
    GeometricApproximation :=
  samples.2.2.1.val

/-- The retained sheet stream is the original scaled unit-output program. -/
theorem sheet_eq (samples : TerminalSamples charts component data center input output apart) :
    samples.sheet = valueSamples curve input apart output.geometric :=
  samples.2.2.1.property

/-- Read the single saved global terminal over that actual y stream. -/
@[expose] def terminal (samples : TerminalSamples charts component data center input output apart) :
    Progressive.Terminal data center sheets samples.sheet :=
  samples.2.2.2

/-- The original x program agrees with its same retained geometric samples. -/
def base_equivalent (samples : TerminalSamples charts component data center input output apart) :
    NamedEquivalent samples.image.1.name samples.base.toApproximation.toNamed := by
  have original := progressiveBase_equivalent curve input apart
  exact Eq.mpr (congrArg (fun pair : CoherentNamed × CoherentNamed =>
    NamedEquivalent pair.1.name samples.base.toApproximation.toNamed) samples.image_eq)
      (Eq.mpr (congrArg (fun stream : GeometricApproximation =>
        NamedEquivalent (charts.image component input output apart).1.name stream.toApproximation.toNamed)
        samples.base_eq) original)

/-- The original y program agrees with the same retained scaled unit samples. -/
def sheet_equivalent (samples : TerminalSamples charts component data center input output apart) :
    NamedEquivalent samples.image.2.name samples.sheet.toApproximation.toNamed := by
  have original := valueSamples_equivalent curve input apart output.geometric
  exact Eq.mpr (congrArg (fun pair : CoherentNamed × CoherentNamed =>
    NamedEquivalent pair.2.name samples.sheet.toApproximation.toNamed) samples.image_eq)
      (Eq.mpr (congrArg (fun stream : GeometricApproximation =>
        NamedEquivalent (charts.image component input output apart).2.name stream.toApproximation.toNamed)
        samples.sheet_eq) original)

/-- The unrestricted linear terminal recovers the same actual infinity x program.

The original component equation and both original channel comparisons
supply the entire operational comparison internally. Independent stateful
powers and division programs keep their own comparison schedules.
-/
def terminal_equivalent (samples : TerminalSamples charts component data center input output apart)
    (centerRoot : curve.polynomial.eval center = 0) :
    NamedEquivalent samples.terminal.value.name samples.image.1.name := by
  have originalEquation := charts.image_equation component input output apart
  have retainedEquation : NamedEquivalent
      (Name.Coherent.Power.positivePower samples.image.2 (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial samples.image.1).name :=
    Eq.mpr (congrArg (fun pair : CoherentNamed × CoherentNamed => NamedEquivalent
      (Name.Coherent.Power.positivePower pair.2 (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial pair.1).name) samples.image_eq) originalEquation
  have convention := Name.Coherent.Power.positivePower_equivalent_namedPower samples.image.2 (sheets - 1)
  have count : sheets - 1 + 1 = sheets :=
    Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) curve.sheetsAtLeastTwo)
  rw [count] at convention
  have powerComparison := Name.Coherent.Power.namedPower_respects samples.image.2
    (CoherentNamed.ofApproximation samples.sheet.toApproximation) samples.sheet_equivalent sheets
  have equation := retainedEquation.symm.trans
    (convention.trans (powerComparison.trans samples.terminal.power_equivalent.symm))
  exact samples.terminal.equivalent_of_equation centerRoot samples.image.1 samples.base samples.base_equivalent equation

end TerminalSamples

section InverseDerivatives

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation.Track.Inverse
open Purelib.Approximation.Rational
open Purelib.Calculus

variable {charts : ComponentCoordinates prepared} {component : Fin prepared.components.components.length}
  {data : RootData curve.polynomial} {input : GeometricApproximation}
  {inside : ∀ index, (charts.inverseBox component data).Contains (input.sample index)}

namespace InverseSource

/-- Every actual inverse-source unit reading is nonzero by its same retained derivative margin.

The original power derivative vanishes at zero because the actual sheet
count is at least two. Its positive source margin therefore excludes zero
at the original paid reading, including observations of the parameter apex.
-/
theorem unit_sample_ne_zero (source : InverseSource charts component data input inside) (index : Nat) :
    source.unit.sample index ≠ 0 :=
  source.unit.sample_nonzero source.unitPossibleApart index

end InverseSource

namespace InverseSamples

/-- The exact two-sample first-order remainder claim for the retained inverse parameter.

Both input programs, inverse caches and independent observation indices
remain arguments. The bound retains the original source derivative margin,
inverse remainder, rational-target error and both finite residual payments.
-/
@[expose] def ParameterRemainder
    (actualData : RootData curve.polynomial)
    (firstInput secondInput : GeometricApproximation)
    {firstInside : ∀ index, (charts.inverseBox component actualData).Contains (firstInput.sample index)}
    {secondInside : ∀ index, (charts.inverseBox component actualData).Contains (secondInput.sample index)}
    (first : InverseSamples charts component actualData firstInput firstInside)
    (second : InverseSamples charts component actualData secondInput secondInside)
    (firstIndex secondIndex : Nat) : Prop :=
    let firstPoint := firstInput.sample firstIndex
    let lastPoint := secondInput.sample secondIndex
    let lastUnit := second.source.unit.sample secondIndex
    let margin := (charts.realization component).val.2.2.sourceSeparation.margin
    let inverseBound :=
      32 * (16 * (charts.coordinates component).inverse.remainder / margin ^ 3) *
        (Norm.Basic.normSq
          (actualData.inverseUnitTarget sheets firstPoint - actualData.inverseUnitTarget sheets lastPoint) +
          quarterRadius 1 firstIndex +
          quarterRadius 1 secondIndex) ^ 2 +
        4 * (quarterRadius 1 firstIndex +
          quarterRadius 1 secondIndex) / margin
    let targetBound :=
      32 * Norm.Basic.normSq actualData.leading * Norm.Basic.normSq actualData.trailing *
        Norm.Basic.normSq (firstPoint ^ sheets - lastPoint ^ sheets -
          (firstPoint - lastPoint) * ((sheets : Canonical) * lastPoint ^ (sheets - 1))) +
      128 * Norm.Basic.normSq actualData.leading * Norm.Basic.normSq actualData.trailing ^ 2 *
        Norm.Basic.normSq (firstPoint ^ sheets - lastPoint ^ sheets) ^ 2
    Norm.Basic.normSq (first.parameter.sample firstIndex - second.parameter.sample secondIndex -
      (firstPoint - lastPoint) * actualData.inverseParameterSlope sheets lastPoint lastUnit) ≤
      2 * (Norm.Basic.normSq firstPoint * (2 * (inverseBound + targetBound / margin)) +
        Norm.Basic.normSq (firstPoint - lastPoint) ^ 2 *
          (Norm.Basic.normSq (actualData.inverseUnitSlope sheets lastPoint) / margin))

/-- The actual saved product parameter has its paid first-order bound in the original reciprocal input.

Both inputs, source inverse families and product readings are supplied
values. The same rational target coefficient feeds the original inverse
Taylor estimate, retaining each independently paid residual. The target's
power error and squared displacement are bounded on the actual paid domain.
-/
theorem parameter_remainder_le
    (actualData : RootData curve.polynomial)
    (firstInput secondInput : GeometricApproximation)
    {firstInside : ∀ index, (charts.inverseBox component actualData).Contains (firstInput.sample index)}
    {secondInside : ∀ index, (charts.inverseBox component actualData).Contains (secondInput.sample index)}
    (first : InverseSamples charts component actualData firstInput firstInside)
    (second : InverseSamples charts component actualData secondInput secondInside)
    (firstIndex secondIndex : Nat) :
    let firstPoint := firstInput.sample firstIndex
    let lastPoint := secondInput.sample secondIndex
    let lastUnit := second.source.unit.sample secondIndex
    let margin := (charts.realization component).val.2.2.sourceSeparation.margin
    let inverseBound :=
      32 * (16 * (charts.coordinates component).inverse.remainder / margin ^ 3) *
        (Norm.Basic.normSq
          (actualData.inverseUnitTarget sheets firstPoint - actualData.inverseUnitTarget sheets lastPoint) +
          quarterRadius 1 firstIndex +
          quarterRadius 1 secondIndex) ^ 2 +
        4 * (quarterRadius 1 firstIndex +
          quarterRadius 1 secondIndex) / margin
    let targetBound :=
      32 * Norm.Basic.normSq actualData.leading * Norm.Basic.normSq actualData.trailing *
        Norm.Basic.normSq (firstPoint ^ sheets - lastPoint ^ sheets -
          (firstPoint - lastPoint) * ((sheets : Canonical) * lastPoint ^ (sheets - 1))) +
      128 * Norm.Basic.normSq actualData.leading * Norm.Basic.normSq actualData.trailing ^ 2 *
        Norm.Basic.normSq (firstPoint ^ sheets - lastPoint ^ sheets) ^ 2
    Norm.Basic.normSq (first.parameter.sample firstIndex - second.parameter.sample secondIndex -
      (firstPoint - lastPoint) * actualData.inverseParameterSlope sheets lastPoint lastUnit) ≤
      2 * (Norm.Basic.normSq firstPoint * (2 * (inverseBound + targetBound / margin)) +
        Norm.Basic.normSq (firstPoint - lastPoint) ^ 2 *
          (Norm.Basic.normSq (actualData.inverseUnitSlope sheets lastPoint) / margin)) := by
  let firstPoint := firstInput.sample firstIndex
  let lastPoint := secondInput.sample secondIndex
  let firstUnit := first.source.unit.sample firstIndex
  let lastUnit := second.source.unit.sample secondIndex
  let margin := (charts.realization component).val.2.2.sourceSeparation.margin
  let derivative := (sheets : Canonical) * lastUnit ^ (sheets - 1)
  let firstTarget := actualData.inverseUnitTarget sheets firstPoint
  let lastTarget := actualData.inverseUnitTarget sheets lastPoint
  let slope := actualData.inverseUnitSlope sheets lastPoint
  have derivativeRead :
      (GCD.derivative (Power.Gaussian.rootPolynomial
        ((curve.infinityPolynomial curve.infinityBasePower).eval charts.site.val.center) curve.rootDegree)).eval
          lastUnit = derivative :=
    Power.Gaussian.derivative_eval _ lastUnit curve.rootDegree
  have firstRead : firstUnit = first.source.original.geometric.sample firstIndex :=
    congrArg (fun value : GeometricApproximation => value.sample firstIndex) first.source.unit_eq
  have lastRead : lastUnit = second.source.original.geometric.sample secondIndex :=
    congrArg (fun value : GeometricApproximation => value.sample secondIndex) second.source.unit_eq
  have inverse := Neighborhood.CoordinateSamples.readings_remainder_bound_of_values
    first.source.original second.source.original firstIndex secondIndex firstUnit lastUnit firstTarget lastTarget
    derivative firstRead lastRead (first.source.target_sample firstIndex).symm
    (second.source.target_sample secondIndex).symm derivativeRead.symm
  have originalLower := second.source.original.derivative_lower_of_sample secondIndex lastUnit lastRead
  have lower : margin ≤ Norm.Basic.normSq derivative :=
    originalLower.trans_eq (congrArg Norm.Basic.normSq derivativeRead)
  have target := actualData.inverseUnitTarget_remainder_le sheets firstPoint lastPoint
    (charts.inverse_displacement_small component actualData firstPoint (firstInside firstIndex))
    (charts.inverse_displacement_small component actualData lastPoint (secondInside secondIndex))
  have numeric := Secant.Gaussian.Arithmetic.product_target_remainder_le
    firstPoint lastPoint firstUnit lastUnit firstTarget lastTarget slope derivative margin _ _
    (charts.realization component).val.2.2.sourceSeparation.margin_pos lower inverse target
  have parameters := congrArg₂ (fun firstParameter lastParameter : Canonical =>
    Norm.Basic.normSq (firstParameter - lastParameter - (firstPoint - lastPoint) *
      actualData.inverseParameterSlope sheets lastPoint lastUnit)) (parameter_sample first firstIndex)
        (parameter_sample second secondIndex)
  have slopeRead := congrArg (fun coefficient : Canonical => Norm.Basic.normSq
    (firstPoint * firstUnit - lastPoint * lastUnit - (firstPoint - lastPoint) * coefficient))
      (actualData.inverseParameterSlope_eq sheets lastPoint lastUnit)
  exact (parameters.trans slopeRead).trans_le numeric

/-- At a zero input reading the actual saved product coefficient is nonzero in its original inverse source.

Only this observation is identified with the zero parameter. Its source
unit remains the supplied finite reading with the retained positive power
derivative margin; no whole-program origin identity is inferred.
-/
theorem parameter_slope_ne_zero_at_zero
    (actualData : RootData curve.polynomial)
    (actualInput : GeometricApproximation)
    {actualInside : ∀ index, (charts.inverseBox component actualData).Contains (actualInput.sample index)}
    (samples : InverseSamples charts component actualData actualInput actualInside) (index : Nat)
    (zero : actualInput.sample index = 0) :
    actualData.inverseParameterSlope sheets (actualInput.sample index) (samples.source.unit.sample index) ≠ 0 := by
  have reading : actualData.inverseParameterSlope sheets (actualInput.sample index)
      (samples.source.unit.sample index) = samples.source.unit.sample index :=
    (congrArg (fun point : Canonical => actualData.inverseParameterSlope sheets point
      (samples.source.unit.sample index)) zero).trans
      (actualData.inverseParameterSlope_zero sheets (samples.source.unit.sample index))
  exact fun vanishes => InverseSource.unit_sample_ne_zero samples.source index (reading.symm.trans vanishes)

end InverseSamples

/-- A cached original source bound, positive coefficient margin and the original finite residual payment.

This exact tuple uses scalar subtypes and the existing Search.Selection.
It retains no new regularity certificate: the saved box identity and margin
formula are read separately from the later-stage coefficient theorem.
-/
@[expose] def InverseParameterPayment (actualCharts : ComponentCoordinates prepared)
    (actualComponent : Fin prepared.components.components.length)
    (actualData : RootData curve.polynomial) (minimum : Nat) : Type :=
  (bound : {value : Fraction.Rational //
    value = (actualCharts.coordinates actualComponent).inverse.state.box.normSqBound}) ×
  (_margin : {value : Fraction.Rational //
    value = actualData.inverseParameterMargin sheets bound.val ∧ 0 < value}) ×
    Geometric.Search.Selection 16 minimum
      (Norm.Basic.normSq actualData.leading / 2)

/-- Compute the original source-box margin and one bounded residual selection before coefficient observations.

The actual charts and linear coefficient table are numerical value arguments.
The box bound and margin are retained once, and the original search keeps
its fuel, attained allowance and complete future-stage payment law.
-/
def prepareInverseParameterPayment (actualCharts : ComponentCoordinates prepared)
    (actualComponent : Fin prepared.components.components.length)
    (actualData : RootData curve.polynomial) (minimum : Nat) :
    InverseParameterPayment actualCharts actualComponent actualData minimum := by
  let bound : {value : Fraction.Rational //
      value = (actualCharts.coordinates actualComponent).inverse.state.box.normSqBound} :=
    ⟨(actualCharts.coordinates actualComponent).inverse.state.box.normSqBound, rfl⟩
  have nonnegative : 0 ≤ bound.val :=
    Box.normSqBound_nonneg (actualCharts.coordinates actualComponent).inverse.state.box
  let value := actualData.inverseParameterMargin sheets bound.val
  let margin : {value : Fraction.Rational //
      value = actualData.inverseParameterMargin sheets bound.val ∧ 0 < value} :=
    ⟨value, rfl, actualData.inverseParameterMargin_positive sheets bound.val nonnegative⟩
  let selected := Geometric.Search.Selection.build 16
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 16) (by decide)) minimum
    (Norm.Basic.normSq actualData.leading / 2)
    (Fraction.Order.Field.div_pos_direct (Norm.Basic.normSq_pos actualData.leadingNonzero)
      (Fraction.Cast.Order.natCast_pos_direct (n := 2) (by decide)))
  exact ⟨bound, margin, selected⟩

namespace InverseSamples

/-- Every paid later reading has the retained positive coefficient bound in the same original inverse domain.

The existing inverse residual pays the complete finite numerator defect.
Both the original unit reading and reciprocal input are retained values;
the same selection works at every later index, including zero input readings.
-/
theorem parameter_slope_bound
    (actualCharts : ComponentCoordinates prepared)
    (actualComponent : Fin prepared.components.components.length)
    (actualData : RootData curve.polynomial)
    (actualInput : GeometricApproximation)
    {actualInside : ∀ index,
      (actualCharts.inverseBox actualComponent actualData).Contains (actualInput.sample index)}
    (samples : InverseSamples actualCharts actualComponent actualData actualInput actualInside)
    {minimum : Nat} (payment : InverseParameterPayment actualCharts actualComponent actualData minimum)
    (index : Nat) (later : payment.2.2.stage ≤ index) :
    payment.2.1.val ≤ Norm.Basic.normSq (actualData.inverseParameterSlope sheets
      (actualInput.sample index) (samples.source.unit.sample index)) ∧
    actualData.inverseParameterSlope sheets (actualInput.sample index) (samples.source.unit.sample index) ≠ 0 := by
  let point := actualInput.sample index
  let unit := samples.source.unit.sample index
  let derivative := (sheets : Canonical) * unit ^ (sheets - 1)
  have sampleRead : unit = samples.source.original.geometric.sample index :=
    congrArg (fun value : GeometricApproximation => value.sample index) samples.source.unit_eq
  have derivativeRead :
      (GCD.derivative (Power.Gaussian.rootPolynomial
        ((curve.infinityPolynomial curve.infinityBasePower).eval actualCharts.site.val.center) curve.rootDegree)).eval
          unit = derivative :=
    Power.Gaussian.derivative_eval _ unit curve.rootDegree
  have originalNonzero := samples.source.original.derivative_ne_zero_of_sample index unit sampleRead
  have derivativeNonzero : derivative ≠ 0 :=
    fun zero => originalNonzero (derivativeRead.trans zero)
  have residual : Norm.Basic.normSq
      (unit ^ sheets - actualData.leading - actualData.inverseUnitTarget sheets point) ≤
      quarterRadius 1 index :=
    Eq.mp (congrArg (fun target : Canonical => Norm.Basic.normSq
      (unit ^ sheets - actualData.leading - target) ≤ quarterRadius 1 index)
      (samples.source.target_sample index)) (samples.source.unit_residual index)
  have scalar : 16 * quarterRadius 1 index =
      quarterRadius 16 index := by
    simp only [-eq_self, -iff_self, quarterRadius_eq_mul_pow,
      Fraction.one_mul]
    rfl
  have amplified := (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct residual
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 16) (by decide))).trans_eq scalar
  have paid := amplified.trans_lt (payment.2.2.later_accurate later)
  have originalBound := Box.normSq_le_normSqBound (samples.source.unit_inside index)
  have unitBound : Norm.Basic.normSq unit ≤ payment.1.val :=
    Eq.mpr (congrArg (fun bound : Fraction.Rational => Norm.Basic.normSq unit ≤ bound)
      payment.1.property) originalBound
  have boundNonnegative : 0 ≤ payment.1.val :=
    Eq.mpr (congrArg (fun bound : Fraction.Rational => 0 ≤ bound) payment.1.property)
      (Box.normSqBound_nonneg (actualCharts.coordinates actualComponent).inverse.state.box)
  have original := actualData.inverseParameterSlope_lower sheets point unit
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo) derivativeNonzero
    payment.1.val boundNonnegative unitBound
    (actualCharts.inverse_displacement_small actualComponent actualData point (actualInside index)) paid.le
  have lower : payment.2.1.val ≤ Norm.Basic.normSq
      (actualData.inverseParameterSlope sheets point unit) :=
    Eq.mpr (congrArg (fun margin : Fraction.Rational => margin ≤ Norm.Basic.normSq
      (actualData.inverseParameterSlope sheets point unit)) payment.2.1.property.1) original
  exact ⟨lower, fun zero => payment.2.1.property.2.2
    (lower.trans_eq ((congrArg Norm.Basic.normSq zero).trans Norm.Basic.normSq_zero))⟩

end InverseSamples

section ParameterTraces

open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Approximation.Gaussian.Sequence.Geometric (Channel)

namespace InverseParameterPayment

/-- The original inverse payment with one retained set of analytic constants for actual parameter traces.

The box, two monomial folds, source derivative margin and inverse Taylor
factor belong to the same saved inverse domain. The final factor uses
only these constants; no finite observed difference occurs in its formula.
-/
@[expose] def TraceBounds
    (actualCharts : ComponentCoordinates prepared) (actualComponent : Fin prepared.components.components.length)
    (actualData : RootData curve.polynomial) {minimum : Nat}
    (_payment : InverseParameterPayment actualCharts actualComponent actualData minimum)
    (factor : {value : Canonical // value = actualData.leading⁻¹}) : Type :=
  (box : {value : Box // value = actualCharts.inverseBox actualComponent actualData}) ×
  (lipschitz : {value : Fraction.Rational // value = Bounds.Box.denseLipschitzBound
    (Power.Gaussian.rootPolynomial 0 curve.rootDegree) box.val}) ×
  ((taylor : {value : Fraction.Rational // value = Bounds.Box.Taylor.denseTaylorRemainderBound
    (Power.Gaussian.rootPolynomial 0 curve.rootDegree) box.val}) ×
  (margin : {value : Fraction.Rational //
    value = (actualCharts.realization actualComponent).val.2.2.sourceSeparation.margin ∧ 0 < value}) ×
  (inverse : {value : Fraction.Rational //
    value = 16 * (actualCharts.coordinates actualComponent).inverse.remainder / margin.val ^ 3 ∧ 0 ≤ value}) ×
  (target : {value : Fraction.Rational // value =
    16 * normSq actualData.leading * normSq actualData.trailing * lipschitz.val}) ×
  (remainder : {value : Fraction.Rational // value =
    32 * normSq actualData.leading * normSq actualData.trailing * taylor.val +
      128 * normSq actualData.leading * normSq actualData.trailing ^ 2 * lipschitz.val ^ 2}) ×
  ({value : Canonical // value = actualData.trailing * factor.val} ×
  {value : Fraction.Rational // value = max 0
    (4 * (32 * inverse.val * (target.val + 1) ^ 2 + 1 + remainder.val / margin.val) +
      2 * target.val / margin.val)}))

/-- Prepare the actual inverse-domain folds and uniform parameter-trace factor once before path-edge callbacks. -/
def prepareTraceBounds (actualCharts : ComponentCoordinates prepared)
    (actualComponent : Fin prepared.components.components.length) (actualData : RootData curve.polynomial)
    {minimum : Nat} (payment : InverseParameterPayment actualCharts actualComponent actualData minimum)
    (factor : {value : Canonical // value = actualData.leading⁻¹}) :
    TraceBounds actualCharts actualComponent actualData payment factor := by
  let box := actualCharts.inverseBox actualComponent actualData
  let polynomial := Power.Gaussian.rootPolynomial 0 curve.rootDegree
  let lipschitz := Bounds.Box.denseLipschitzBound polynomial box
  let taylor := Bounds.Box.Taylor.denseTaylorRemainderBound polynomial box
  let margin := (actualCharts.realization actualComponent).val.2.2.sourceSeparation.margin
  have marginPositive : 0 < margin :=
    (actualCharts.realization actualComponent).val.2.2.sourceSeparation.margin_pos
  let inverse := 16 * (actualCharts.coordinates actualComponent).inverse.remainder / margin ^ 3
  have remainderNonnegative : 0 ≤ (actualCharts.coordinates actualComponent).inverse.remainder := by
    rewrite [(actualCharts.coordinates actualComponent).inverse.remainder_eq]
    exact (Bounds.Box.Taylor.denseTaylorRemainderBound_pos _ _).le
  have inverseNonnegative : 0 ≤ inverse := Fraction.Order.Field.div_nonneg_direct
    (Order.Arithmetic.mul_nonneg_direct (by decide) remainderNonnegative)
    (Order.Arithmetic.pow_nonneg_direct marginPositive.le 3)
  let target := 16 * normSq actualData.leading * normSq actualData.trailing * lipschitz
  let remainder := 32 * normSq actualData.leading * normSq actualData.trailing * taylor +
    128 * normSq actualData.leading * normSq actualData.trailing ^ 2 * lipschitz ^ 2
  let coefficient := actualData.trailing * factor.val
  let uniform := max 0 (4 * (32 * inverse * (target + 1) ^ 2 + 1 + remainder / margin) + 2 * target / margin)
  exact ⟨⟨box, rfl⟩, ⟨lipschitz, rfl⟩, ⟨taylor, rfl⟩, ⟨margin, rfl, marginPositive⟩,
    ⟨inverse, rfl, inverseNonnegative⟩, ⟨target, rfl⟩, ⟨remainder, rfl⟩,
    ⟨coefficient, rfl⟩, ⟨uniform, rfl⟩⟩

namespace TraceBounds

variable {actualCharts : ComponentCoordinates prepared}
  {actualComponent : Fin prepared.components.components.length} {actualData : RootData curve.polynomial}
  {minimum : Nat} {payment : InverseParameterPayment actualCharts actualComponent actualData minimum}
  {factor : {value : Canonical // value = actualData.leading⁻¹}}

/-- The same original inverse input box retained before all coefficient folds. -/
@[expose] def box (bounds : TraceBounds actualCharts actualComponent actualData payment factor) :
    {value : Box // value = actualCharts.inverseBox actualComponent actualData} :=
  bounds.1

/-- The actual retained monomial Lipschitz multiplier. -/
@[expose] def lipschitz (bounds : TraceBounds actualCharts actualComponent actualData payment factor) :
    {value : Fraction.Rational // value = Bounds.Box.denseLipschitzBound
      (Power.Gaussian.rootPolynomial 0 curve.rootDegree) bounds.box.val} :=
  bounds.2.1

/-- The actual retained monomial Taylor multiplier. -/
@[expose] def taylor (bounds : TraceBounds actualCharts actualComponent actualData payment factor) :
    {value : Fraction.Rational // value = Bounds.Box.Taylor.denseTaylorRemainderBound
      (Power.Gaussian.rootPolynomial 0 curve.rootDegree) bounds.box.val} :=
  bounds.2.2.1

/-- The original positive inverse-source derivative margin. -/
@[expose] def margin (bounds : TraceBounds actualCharts actualComponent actualData payment factor) :
    {value : Fraction.Rational //
      value = (actualCharts.realization actualComponent).val.2.2.sourceSeparation.margin ∧ 0 < value} :=
  bounds.2.2.2.1

/-- The actual cached original inverse Taylor factor. -/
@[expose] def inverse (bounds : TraceBounds actualCharts actualComponent actualData payment factor) :
    {value : Fraction.Rational //
      value = 16 * (actualCharts.coordinates actualComponent).inverse.remainder / bounds.margin.val ^ 3 ∧
        0 ≤ value} :=
  bounds.2.2.2.2.1

/-- The uniform target-displacement and target-slope multiplier. -/
@[expose] def target (bounds : TraceBounds actualCharts actualComponent actualData payment factor) :
    {value : Fraction.Rational // value =
      16 * normSq actualData.leading * normSq actualData.trailing * bounds.lipschitz.val} :=
  bounds.2.2.2.2.2.1

/-- The uniform quadratic rational-target multiplier. -/
@[expose] def remainder (bounds : TraceBounds actualCharts actualComponent actualData payment factor) :
    {value : Fraction.Rational // value =
      32 * normSq actualData.leading * normSq actualData.trailing * bounds.taylor.val +
        128 * normSq actualData.leading * normSq actualData.trailing ^ 2 * bounds.lipschitz.val ^ 2} :=
  bounds.2.2.2.2.2.2.1

/-- The cached coefficient reusing the supplied original leading inverse. -/
@[expose] def coefficient (bounds : TraceBounds actualCharts actualComponent actualData payment factor) :
    {value : Canonical // value = actualData.trailing * factor.val} :=
  bounds.2.2.2.2.2.2.2.1

/-- The retained domain-only parameter-trace factor. -/
@[expose] def uniform (bounds : TraceBounds actualCharts actualComponent actualData payment factor) :
    {value : Fraction.Rational // value = max 0
      (4 * (32 * bounds.inverse.val * (bounds.target.val + 1) ^ 2 + 1 + bounds.remainder.val / bounds.margin.val) +
        2 * bounds.target.val / bounds.margin.val)} :=
  bounds.2.2.2.2.2.2.2.2

/-- The retained parameter-trace factor is nonnegative. -/
theorem uniform_nonnegative (bounds : TraceBounds actualCharts actualComponent actualData payment factor) :
    0 ≤ bounds.uniform.val :=
  Eq.mpr (congrArg (fun value : Fraction.Rational => 0 ≤ value) bounds.uniform.property)
    (Fraction.Order.Basic.le_max_left _ _)

end TraceBounds

end InverseParameterPayment

namespace InverseSamples

/-- Two paid original observations satisfy the same domain-only quadratic parameter estimate.

The original independent-stage remainder supplies every residual term.
The original box's retained folds pay the power and rational-target terms;
only the two finite residual allowances are made small relative to the
actual input displacement. Neither the original inverse queries nor the
domain-only factor are changed by that displacement.
-/
theorem parameter_remainder_bound_of_paid
    (actualCharts : ComponentCoordinates prepared)
    (actualComponent : Fin prepared.components.components.length) (actualData : RootData curve.polynomial)
    {minimum : Nat} (payment : InverseParameterPayment actualCharts actualComponent actualData minimum)
    (factor : {value : Canonical // value = actualData.leading⁻¹})
    (bounds : InverseParameterPayment.TraceBounds actualCharts actualComponent actualData payment factor)
    (firstInput secondInput : GeometricApproximation)
    {firstInside : ∀ stage, (actualCharts.inverseBox actualComponent actualData).Contains (firstInput.sample stage)}
    {secondInside : ∀ stage, (actualCharts.inverseBox actualComponent actualData).Contains (secondInput.sample stage)}
    (first : InverseSamples actualCharts actualComponent actualData firstInput firstInside)
    (second : InverseSamples actualCharts actualComponent actualData secondInput secondInside)
    (firstIndex secondIndex : Nat)
    (small : quarterRadius 1 firstIndex + quarterRadius 1 secondIndex ≤
      normSq (firstInput.sample firstIndex - secondInput.sample secondIndex))
    (paid : quarterRadius 1 firstIndex + quarterRadius 1 secondIndex ≤
      bounds.margin.val * normSq (firstInput.sample firstIndex - secondInput.sample secondIndex) ^ 2 / 4) :
    normSq (first.parameter.sample firstIndex - second.parameter.sample secondIndex -
      (firstInput.sample firstIndex - secondInput.sample secondIndex) *
        actualData.inverseParameterSlope sheets (secondInput.sample secondIndex)
          (second.source.unit.sample secondIndex)) ≤
      bounds.uniform.val * normSq (firstInput.sample firstIndex - secondInput.sample secondIndex) ^ 2 := by
  let firstPoint := firstInput.sample firstIndex
  let lastPoint := secondInput.sample secondIndex
  let difference := normSq (firstPoint - lastPoint)
  let residual := quarterRadius 1 firstIndex + quarterRadius 1 secondIndex
  let targetError := normSq
    (actualData.inverseUnitTarget sheets firstPoint - actualData.inverseUnitTarget sheets lastPoint)
  let targetRemainder :=
    32 * normSq actualData.leading * normSq actualData.trailing *
      normSq (firstPoint ^ sheets - lastPoint ^ sheets -
        (firstPoint - lastPoint) * ((sheets : Canonical) * lastPoint ^ (sheets - 1))) +
      128 * normSq actualData.leading * normSq actualData.trailing ^ 2 *
        normSq (firstPoint ^ sheets - lastPoint ^ sheets) ^ 2
  let slopeNorm := normSq (actualData.inverseUnitSlope sheets lastPoint)
  have firstBox : bounds.box.val.Contains firstPoint :=
    Eq.mpr (congrArg (fun box : Box => box.Contains firstPoint) bounds.box.property) (firstInside firstIndex)
  have lastBox : bounds.box.val.Contains lastPoint :=
    Eq.mpr (congrArg (fun box : Box => box.Contains lastPoint) bounds.box.property) (secondInside secondIndex)
  have firstSmall := actualCharts.inverse_displacement_small actualComponent actualData firstPoint
    (firstInside firstIndex)
  have lastSmall := actualCharts.inverse_displacement_small actualComponent actualData lastPoint
    (secondInside secondIndex)
  have targetBound : targetError ≤ bounds.target.val * difference :=
    (actualData.inverseUnitTarget_box_difference_le curve.rootDegree bounds.box.val
      bounds.lipschitz.val bounds.lipschitz.property firstPoint lastPoint firstBox lastBox
      firstSmall lastSmall).trans_eq
        (congrArg (fun value : Fraction.Rational => value * difference) bounds.target.property.symm)
  have targetBoundPair := actualData.inverseUnitTarget_box_remainder_le curve.rootDegree bounds.box.val
    bounds.lipschitz.val bounds.taylor.val bounds.lipschitz.property bounds.taylor.property
    firstPoint lastPoint firstBox lastBox firstSmall lastSmall
  have remainderBound : targetRemainder ≤ bounds.remainder.val * difference ^ 2 :=
    targetBoundPair.1.trans_eq
      (congrArg (fun value : Fraction.Rational => value * difference ^ 2) bounds.remainder.property.symm)
  have powerSlope := Bounds.Box.normSq_derivative_eval_le_denseLipschitzBound
    (Power.Gaussian.rootPolynomial 0 curve.rootDegree) lastBox
  change normSq ((GCD.derivative (Power.Gaussian.rootPolynomial 0 curve.rootDegree)).eval lastPoint) ≤ _
    at powerSlope
  rewrite [Power.Gaussian.derivative_eval, ← bounds.lipschitz.property] at powerSlope
  have slopeBound : slopeNorm ≤ bounds.target.val :=
    (actualData.inverseUnitSlope_normSq_le sheets lastPoint lastSmall bounds.lipschitz.val powerSlope).trans_eq
      bounds.target.property.symm
  have remainderNonnegative : 0 ≤ targetRemainder := by
    refine (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Order.Arithmetic.add_le_add_direct ?_ ?_)
    · exact Order.Arithmetic.mul_nonneg_direct
        (Order.Arithmetic.mul_nonneg_direct
          (Order.Arithmetic.mul_nonneg_direct
            (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 32) (by decide))
            (normSq_nonneg _)) (normSq_nonneg _))
        (normSq_nonneg _)
    · exact Order.Arithmetic.mul_nonneg_direct
        (Order.Arithmetic.mul_nonneg_direct
          (Order.Arithmetic.mul_nonneg_direct
            (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 128) (by decide)) (normSq_nonneg _))
          (Order.Arithmetic.sq_nonneg_direct _))
        (Order.Arithmetic.sq_nonneg_direct _)
  have residualNonnegative : 0 ≤ residual :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Order.Arithmetic.add_le_add_direct
        (quarterRadius_nonneg (show (0 : Fraction.Rational) ≤ 1 by decide) firstIndex)
        (quarterRadius_nonneg (show (0 : Fraction.Rational) ≤ 1 by decide) secondIndex))
  let sourceMargin := (actualCharts.realization actualComponent).val.2.2.sourceSeparation.margin
  let sourceInverse := 16 * (actualCharts.coordinates actualComponent).inverse.remainder / sourceMargin ^ 3
  let paidBoundary (inverse margin : Fraction.Rational) :=
    2 * (normSq firstPoint * (2 * (32 * inverse * (targetError + residual) ^ 2 +
      4 * residual / margin + targetRemainder / margin)) + difference ^ 2 * (slopeNorm / margin))
  have original : normSq (first.parameter.sample firstIndex - second.parameter.sample secondIndex -
      (firstPoint - lastPoint) * actualData.inverseParameterSlope sheets lastPoint
        (second.source.unit.sample secondIndex)) ≤ paidBoundary sourceInverse sourceMargin := by
    have saved := parameter_remainder_le (charts := actualCharts) (component := actualComponent)
      actualData firstInput secondInput first second firstIndex secondIndex
    have errorSum : targetError + quarterRadius 1 firstIndex +
        quarterRadius 1 secondIndex = targetError + residual := by
      dsimp only [residual]
      ring1
    exact saved.trans_eq (congrArg (fun allowance : Fraction.Rational =>
      2 * (normSq firstPoint * (2 * (32 * sourceInverse * allowance ^ 2 +
        4 * residual / sourceMargin + targetRemainder / sourceMargin)) +
          difference ^ 2 * (slopeNorm / sourceMargin))) errorSum)
  have inverseRead : bounds.inverse.val = sourceInverse := bounds.inverse.property.1.trans
    (congrArg (fun margin : Fraction.Rational =>
      16 * (actualCharts.coordinates actualComponent).inverse.remainder / margin ^ 3) bounds.margin.property.1)
  have boundaryRead : paidBoundary bounds.inverse.val bounds.margin.val = paidBoundary sourceInverse sourceMargin :=
    congrArg₂ paidBoundary inverseRead bounds.margin.property.1
  have cached : normSq (first.parameter.sample firstIndex - second.parameter.sample secondIndex -
      (firstPoint - lastPoint) * actualData.inverseParameterSlope sheets lastPoint
        (second.source.unit.sample secondIndex)) ≤ paidBoundary bounds.inverse.val bounds.margin.val :=
    Eq.mpr (congrArg (fun limit : Fraction.Rational =>
      normSq (first.parameter.sample firstIndex - second.parameter.sample secondIndex -
        (firstPoint - lastPoint) * actualData.inverseParameterSlope sheets lastPoint
          (second.source.unit.sample secondIndex)) ≤ limit) boundaryRead) original
  have uniform := Secant.Gaussian.Arithmetic.product_parameter_paid_bound
    (value := normSq (first.parameter.sample firstIndex - second.parameter.sample secondIndex -
      (firstPoint - lastPoint) * actualData.inverseParameterSlope sheets lastPoint
        (second.source.unit.sample secondIndex)))
    (difference := difference) (targetError := targetError) (targetRemainder := targetRemainder)
    (slopeNorm := slopeNorm) (firstNorm := normSq firstPoint) (residual := residual)
    (inverseFactor := bounds.inverse.val) (targetFactor := bounds.target.val)
    (remainderFactor := bounds.remainder.val) (margin := bounds.margin.val)
    (normSq_nonneg _) remainderNonnegative residualNonnegative bounds.inverse.property.2
    bounds.margin.property.2 (actualCharts.inverseBox_payment actualComponent actualData firstPoint
      (firstInside firstIndex)).1 targetBound remainderBound slopeBound small paid cached
  have factorBound :
      4 * (32 * bounds.inverse.val * (bounds.target.val + 1) ^ 2 + 1 +
        bounds.remainder.val / bounds.margin.val) + 2 * bounds.target.val / bounds.margin.val ≤
      bounds.uniform.val :=
    Eq.mpr (congrArg (fun value : Fraction.Rational =>
      4 * (32 * bounds.inverse.val * (bounds.target.val + 1) ^ 2 + 1 +
        bounds.remainder.val / bounds.margin.val) + 2 * bounds.target.val / bounds.margin.val ≤ value)
      bounds.uniform.property) (Fraction.Order.Basic.le_max_right _ _)
  exact uniform.trans (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct factorBound
    (Order.Arithmetic.sq_nonneg_direct difference))

/-- The same original inverse domain bounds the full parameter coefficient uniformly at every original reading. -/
theorem parameter_slope_upper
    (actualCharts : ComponentCoordinates prepared)
    (actualComponent : Fin prepared.components.components.length) (actualData : RootData curve.polynomial)
    {minimum : Nat} (payment : InverseParameterPayment actualCharts actualComponent actualData minimum)
    (factor : {value : Canonical // value = actualData.leading⁻¹})
    (bounds : InverseParameterPayment.TraceBounds actualCharts actualComponent actualData payment factor)
    (actualInput : GeometricApproximation)
    {actualInside : ∀ stage, (actualCharts.inverseBox actualComponent actualData).Contains (actualInput.sample stage)}
    (samples : InverseSamples actualCharts actualComponent actualData actualInput actualInside) (stage : Nat) :
    normSq (actualData.inverseParameterSlope sheets (actualInput.sample stage) (samples.source.unit.sample stage)) ≤
      2 * (payment.1.val + bounds.target.val / bounds.margin.val) := by
  let point := actualInput.sample stage
  let unit := samples.source.unit.sample stage
  let derivative := (sheets : Canonical) * unit ^ (sheets - 1)
  let targetSlope := actualData.inverseUnitSlope sheets point
  have derivativeRead :
      (GCD.derivative (Power.Gaussian.rootPolynomial
        ((curve.infinityPolynomial curve.infinityBasePower).eval actualCharts.site.val.center) curve.rootDegree)).eval
          unit = derivative := Power.Gaussian.derivative_eval _ unit curve.rootDegree
  have sampleRead : unit = samples.source.original.geometric.sample stage :=
    congrArg (fun value : GeometricApproximation => value.sample stage) samples.source.unit_eq
  have derivativeBound : bounds.margin.val ≤ normSq derivative :=
    Eq.mpr (congrArg (fun margin : Fraction.Rational => margin ≤ normSq derivative) bounds.margin.property.1)
      ((samples.source.original.derivative_lower_of_sample stage unit sampleRead).trans_eq
        (congrArg normSq derivativeRead))
  have derivativeNonzero : derivative ≠ 0 := by
    intro zero
    exact bounds.margin.property.2.2
      (derivativeBound.trans_eq ((congrArg normSq zero).trans Norm.Basic.normSq_zero))
  have pointInside : bounds.box.val.Contains point :=
    Eq.mpr (congrArg (fun box : Box => box.Contains point) bounds.box.property) (actualInside stage)
  have powerBound := Bounds.Box.normSq_derivative_eval_le_denseLipschitzBound
    (Power.Gaussian.rootPolynomial 0 curve.rootDegree) pointInside
  change normSq ((GCD.derivative (Power.Gaussian.rootPolynomial 0 curve.rootDegree)).eval point) ≤ _
    at powerBound
  rewrite [Power.Gaussian.derivative_eval, ← bounds.lipschitz.property] at powerBound
  have targetBound : normSq targetSlope ≤ bounds.target.val :=
    (actualData.inverseUnitSlope_normSq_le sheets point
      (actualCharts.inverse_displacement_small actualComponent actualData point (actualInside stage))
      bounds.lipschitz.val powerBound).trans_eq bounds.target.property.symm
  have quotient : normSq (targetSlope / derivative) ≤ bounds.target.val / bounds.margin.val :=
    (Gaussian.Field.normSq_div targetSlope derivative derivativeNonzero).trans_le
      (Order.Arithmetic.mul_le_mul_direct targetBound
        (Fraction.Order.Field.inv_le_inv_of_pos_direct bounds.margin.property.2 derivativeBound)
        (Fraction.Order.Field.inv_pos_direct
          (bounds.margin.property.2.trans_le derivativeBound)).le
        ((normSq_nonneg targetSlope).trans targetBound))
  have pointBound := (actualCharts.inverseBox_payment actualComponent actualData point (actualInside stage)).1
  have product : normSq (point * (targetSlope / derivative)) ≤ bounds.target.val / bounds.margin.val :=
    (Norm.Basic.normSq_mul _ _).trans_le
      ((Order.Arithmetic.mul_le_mul_direct pointBound quotient (normSq_nonneg _)
        (show (0 : Fraction.Rational) ≤ 1 by decide)).trans_eq (Fraction.Field.one_mul _))
  have unitBound : normSq unit ≤ payment.1.val :=
    Eq.mpr (congrArg (fun bound : Fraction.Rational => normSq unit ≤ bound) payment.1.property)
      (Box.normSq_le_normSqBound (samples.source.unit_inside stage))
  exact (congrArg normSq (actualData.inverseParameterSlope_eq sheets point unit)).trans_le
    ((Norm.Bounds.normSq_add_le_two _ _).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.add_le_add_direct unitBound product) (by decide)))

end InverseSamples

namespace InverseSamples

/-- The same original parameter Trace with its actual two-stage cache, coefficient and factor readbacks. -/
@[expose] def ParameterTrace
    (actualCharts : ComponentCoordinates prepared)
    (actualComponent : Fin prepared.components.components.length) (actualData : RootData curve.polynomial)
    {minimum : Nat} (payment : InverseParameterPayment actualCharts actualComponent actualData minimum)
    (factor : {value : Canonical // value = actualData.leading⁻¹})
    (bounds : InverseParameterPayment.TraceBounds actualCharts actualComponent actualData payment factor)
    (firstInput secondInput : GeometricApproximation)
    {firstInside : ∀ stage, (actualCharts.inverseBox actualComponent actualData).Contains (firstInput.sample stage)}
    {secondInside : ∀ stage, (actualCharts.inverseBox actualComponent actualData).Contains (secondInput.sample stage)}
    (first : InverseSamples actualCharts actualComponent actualData firstInput firstInside)
    (second : InverseSamples actualCharts actualComponent actualData secondInput secondInside)
    (firstFloor secondFloor : Nat) : Type :=
    {trace : Calculus.Jet.Progressive.Quadratic.Trace (fun index =>
      firstInput.sample (max firstFloor index) - secondInput.sample (max secondFloor index)) //
      ∀ index,
        (trace.certificate index).output = first.parameter.sample (max firstFloor index) ∧
        (trace.certificate index).base = second.parameter.sample (max secondFloor index) ∧
        (trace.certificate index).slope = actualData.inverseParameterSlope sheets
          (secondInput.sample (max secondFloor index)) (second.source.unit.sample (max secondFloor index)) ∧
        (trace.certificate index).factor = bounds.uniform.val ∧
        payment.2.1.val ≤ normSq (trace.certificate index).slope}

/-- The synchronized true-s and component-parameter traces keep one actual original observation profile. -/
@[expose] def ParameterPair
    (actualCharts : ComponentCoordinates prepared)
    (actualComponent : Fin prepared.components.components.length) (actualData : RootData curve.polynomial)
    {minimum : Nat} (payment : InverseParameterPayment actualCharts actualComponent actualData minimum)
    (factor : {value : Canonical // value = actualData.leading⁻¹})
    (bounds : InverseParameterPayment.TraceBounds actualCharts actualComponent actualData payment factor)
    (firstInput secondInput : GeometricApproximation)
    {firstInside : ∀ stage, (actualCharts.inverseBox actualComponent actualData).Contains (firstInput.sample stage)}
    {secondInside : ∀ stage, (actualCharts.inverseBox actualComponent actualData).Contains (secondInput.sample stage)}
    (first : InverseSamples actualCharts actualComponent actualData firstInput firstInside)
    (second : InverseSamples actualCharts actualComponent actualData secondInput secondInside)
    (firstFloor secondFloor : Nat) : Type :=
  {trace : Calculus.Jet.Progressive.Quadratic.Trace (fun index =>
    firstInput.sample (max firstFloor index) - secondInput.sample (max secondFloor index)) //
    ∀ index,
      (trace.certificate index).output = firstInput.sample (max firstFloor index) ∧
      (trace.certificate index).base = secondInput.sample (max secondFloor index) ∧
      (trace.certificate index).slope = 1 ∧ (trace.certificate index).factor = 0} ×
    ParameterTrace actualCharts actualComponent actualData payment factor bounds
      firstInput secondInput first second firstFloor secondFloor

/-- Construct the full quadratic parameter trace from two original inverse query caches and paid later observations.

The two observation floors remain separate. Both coordinate traces use
the same actual input-difference profile at those floors. Each channel
reads its original cache; no inverse query is prepared on a retagged input.
The uniform factor was retained before these callbacks, while the
complete independent-stage residual payments are supplied internally by
the path-word constructor.
-/
def prepareParameterTrace
    (actualCharts : ComponentCoordinates prepared)
    (actualComponent : Fin prepared.components.components.length) (actualData : RootData curve.polynomial)
    {minimum : Nat} (payment : InverseParameterPayment actualCharts actualComponent actualData minimum)
    (factor : {value : Canonical // value = actualData.leading⁻¹})
    (bounds : InverseParameterPayment.TraceBounds actualCharts actualComponent actualData payment factor)
    (firstInput secondInput : GeometricApproximation)
    {firstInside : ∀ stage, (actualCharts.inverseBox actualComponent actualData).Contains (firstInput.sample stage)}
    {secondInside : ∀ stage, (actualCharts.inverseBox actualComponent actualData).Contains (secondInput.sample stage)}
    (first : InverseSamples actualCharts actualComponent actualData firstInput firstInside)
    (second : InverseSamples actualCharts actualComponent actualData secondInput secondInside)
    (firstFloor secondFloor : Nat) (slopePaid : payment.2.2.stage ≤ secondFloor)
    (small : ∀ index, quarterRadius 1 (max firstFloor index) +
      quarterRadius 1 (max secondFloor index) ≤
        normSq (firstInput.sample (max firstFloor index) - secondInput.sample (max secondFloor index)))
    (paid : ∀ index, quarterRadius 1 (max firstFloor index) +
      quarterRadius 1 (max secondFloor index) ≤ bounds.margin.val *
        normSq (firstInput.sample (max firstFloor index) - secondInput.sample (max secondFloor index)) ^ 2 / 4) :
    ParameterPair actualCharts actualComponent actualData payment factor bounds
      firstInput secondInput first second firstFloor secondFloor := by
  let firstOutput := first.parameter
  let secondOutput := second.parameter
  let unit := second.source.unit
  let originalTarget := second.source.target
  let targetSum := originalTarget.add (GeometricApproximation.exact actualData.leading)
  let preceding := secondInput.power (sheets - 1)
  let derivative := (GeometricApproximation.exact (sheets : Canonical)).mul preceding
  let targetSlope := ((GeometricApproximation.exact bounds.coefficient.val).mul derivative).mul
    (targetSum.mul targetSum)
  let unitPreceding := unit.power (sheets - 1)
  let unitDerivative := (GeometricApproximation.exact (sheets : Canonical)).mul unitPreceding
  have unitDerivativeRead (stage : Nat) : unitDerivative.sample stage =
      (sheets : Canonical) * unit.sample stage ^ (sheets - 1) := by
    rewrite [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, unit.power_sample]
    rfl
  have derivativeRead (stage : Nat) :
      (GCD.derivative (Power.Gaussian.rootPolynomial
        ((curve.infinityPolynomial curve.infinityBasePower).eval actualCharts.site.val.center) curve.rootDegree)).eval
          (unit.sample stage) = unitDerivative.sample stage :=
    (Power.Gaussian.derivative_eval _ _ curve.rootDegree).trans (unitDerivativeRead stage).symm
  have derivativeLower (stage : Nat) : bounds.margin.val ≤ normSq (unitDerivative.sample stage) := by
    have sampleRead : unit.sample stage = second.source.original.geometric.sample stage :=
      congrArg (fun value : GeometricApproximation => value.sample stage) second.source.unit_eq
    have original := second.source.original.derivative_lower_of_sample stage (unit.sample stage) sampleRead
    exact Eq.mpr (congrArg (fun margin : Fraction.Rational => margin ≤ normSq (unitDerivative.sample stage))
      bounds.margin.property.1) (original.trans_eq (congrArg normSq (derivativeRead stage)))
  have targetSlopeRead (stage : Nat) : targetSlope.sample stage =
      actualData.inverseUnitSlope sheets (secondInput.sample stage) := by
    change (((GeometricApproximation.exact bounds.coefficient.val).mul derivative).mul
      (targetSum.mul targetSum)).sample stage = _
    simp only [-eq_self, -iff_self, GeometricApproximation.mul_sample,
      GeometricApproximation.exact_sample, GeometricApproximation.power_sample,
      GeometricApproximation.add_sample, derivative, preceding, targetSum, originalTarget,
      second.source.target_sample, bounds.coefficient.property]
    exact (actualData.inverseUnitSlope_eq_target sheets (secondInput.sample stage) factor.val factor.property).symm
  let firstObserved := firstInput.tail firstFloor
  let secondObserved := secondInput.tail secondFloor
  let increment := firstObserved.sub secondObserved
  let inputTrace := Calculus.Jet.Progressive.Quadratic.Trace.differenceOfGeometricApproximations
    firstObserved secondObserved increment (fun index => (firstObserved.sub_sample secondObserved index).symm)
  let firstField := Channel.ofGeometric (firstOutput.tail firstFloor)
  let secondField := Channel.ofGeometric (secondOutput.tail secondFloor)
  let inputField := Channel.ofGeometric (secondInput.tail secondFloor)
  let incrementField := Channel.ofGeometric increment
  let unitField := Channel.ofGeometric (unit.tail secondFloor)
  let targetSlopeField := Channel.ofGeometric (targetSlope.tail secondFloor)
  let derivativeField := Channel.ofGeometric (unitDerivative.tail secondFloor)
  let reciprocalField := derivativeField.reciprocal bounds.margin.val bounds.margin.property.2
    (fun index => derivativeLower (max secondFloor index))
  let slopeField := unitField.add (inputField.mul (targetSlopeField.mul reciprocalField))
  let slope := fun index => unit.sample (max secondFloor index) + secondInput.sample (max secondFloor index) *
    (targetSlope.sample (max secondFloor index) * Gaussian.Field.inv (unitDerivative.sample (max secondFloor index)))
  have slopeRead (index : Nat) : slope index = actualData.inverseParameterSlope sheets
      (secondInput.sample (max secondFloor index)) (unit.sample (max secondFloor index)) := by
    change unit.sample _ + secondInput.sample _ *
      (targetSlope.sample _ * Gaussian.Field.inv (unitDerivative.sample _)) = _
    rewrite [targetSlopeRead, unitDerivativeRead, ← Gaussian.Field.inv_eq,
      actualData.inverseParameterSlope_eq, Algebra.Field.ExplicitField.div_eq_mul_inv]
    rfl
  have scalarPaid (index : Nat) :
      normSq (firstOutput.sample (max firstFloor index) - secondOutput.sample (max secondFloor index) -
        (firstInput.sample (max firstFloor index) - secondInput.sample (max secondFloor index)) * slope index) ≤
      bounds.uniform.val * normSq
        (firstInput.sample (max firstFloor index) - secondInput.sample (max secondFloor index)) ^ 2 :=
    Eq.mpr (congrArg (fun coefficient : Canonical =>
      normSq (firstOutput.sample (max firstFloor index) - secondOutput.sample (max secondFloor index) -
        (firstInput.sample (max firstFloor index) - secondInput.sample (max secondFloor index)) * coefficient) ≤
      bounds.uniform.val * normSq
        (firstInput.sample (max firstFloor index) - secondInput.sample (max secondFloor index)) ^ 2)
      (slopeRead index))
      (parameter_remainder_bound_of_paid actualCharts actualComponent actualData payment factor bounds
        firstInput secondInput first second (max firstFloor index) (max secondFloor index) (small index) (paid index))
  have remainderPaid (index : Nat) :
      Gaussian.Basic.Canonical.normSq
        (firstOutput.sample (max firstFloor index) - secondOutput.sample (max secondFloor index) -
          (firstInput.sample (max firstFloor index) - secondInput.sample (max secondFloor index)) * slope index) ≤
      bounds.uniform.val * Gaussian.Basic.Canonical.normSq
        (firstInput.sample (max firstFloor index) - secondInput.sample (max secondFloor index)) ^ 2 :=
    Eq.mp (congrArg₂ (fun outputSquare inputSquare : Fraction.Rational =>
      outputSquare ≤ bounds.uniform.val * inputSquare ^ 2)
      (Norm.Basic.normSq_eq_canonical
        (firstOutput.sample (max firstFloor index) - secondOutput.sample (max secondFloor index) -
          (firstInput.sample (max firstFloor index) - secondInput.sample (max secondFloor index)) * slope index))
      (Norm.Basic.normSq_eq_canonical
        (firstInput.sample (max firstFloor index) - secondInput.sample (max secondFloor index)))) (scalarPaid index)
  let certificates (index : Nat) : Calculus.Jet.Quadratic.Basic.Certificate
      (firstInput.sample (max firstFloor index) - secondInput.sample (max secondFloor index)) :=
    { base := secondOutput.sample (max secondFloor index)
      output := firstOutput.sample (max firstFloor index)
      slope := slope index
      remainder := firstOutput.sample (max firstFloor index) - secondOutput.sample (max secondFloor index) -
        (firstInput.sample (max firstFloor index) - secondInput.sample (max secondFloor index)) * slope index
      expansion := rfl
      factor := bounds.uniform.val
      factor_nonneg := bounds.uniform_nonnegative
      remainder_le := remainderPaid index }
  let remainderField := (firstField.sub secondField).sub (incrementField.mul slopeField)
  let trace := Calculus.Jet.Progressive.Quadratic.Trace.ofTransport (certificates := certificates)
    (Calculus.Jet.Progressive.Quadratic.Trace.Transport.Channel.transportOfChannels
      incrementField secondField firstField slopeField remainderField)
  refine ⟨inputTrace, trace, ?_⟩
  intro index
  refine ⟨rfl, rfl, slopeRead index, rfl, ?_⟩
  have later : payment.2.2.stage ≤ max secondFloor index := slopePaid.trans
    ((Nat.Order.max_eq_natMax secondFloor index).symm ▸ Nat.Order.le_max_left secondFloor index)
  exact Eq.mpr (congrArg (fun value : Canonical => payment.2.1.val ≤ normSq value) (slopeRead index))
    (parameter_slope_bound actualCharts actualComponent actualData secondInput second payment
      (max secondFloor index) later).1

namespace ParameterTrace

variable {actualCharts : ComponentCoordinates prepared}
  {actualComponent : Fin prepared.components.components.length} {actualData : RootData curve.polynomial}
  {minimum : Nat} {payment : InverseParameterPayment actualCharts actualComponent actualData minimum}
  {factor : {value : Canonical // value = actualData.leading⁻¹}}
  {bounds : InverseParameterPayment.TraceBounds actualCharts actualComponent actualData payment factor}
  {firstInput secondInput : GeometricApproximation}
  {firstInside : ∀ stage, (actualCharts.inverseBox actualComponent actualData).Contains (firstInput.sample stage)}
  {secondInside : ∀ stage, (actualCharts.inverseBox actualComponent actualData).Contains (secondInput.sample stage)}
  {first : InverseSamples actualCharts actualComponent actualData firstInput firstInside}
  {second : InverseSamples actualCharts actualComponent actualData secondInput secondInside}
  {firstFloor secondFloor : Nat}

/-- The trace output retains the original first parameter name, with its own original cofinal observation requests. -/
def output_equivalent
    (trace : ParameterTrace actualCharts actualComponent actualData payment factor bounds
      firstInput secondInput first second firstFloor secondFloor) :
    NamedEquivalent trace.val.outputApproximation.toNamed first.parameter.toApproximation.toNamed :=
  (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq trace.val.outputApproximation
      (first.parameter.tail firstFloor).toApproximation (fun index => (trace.property index).1))).trans
        (Sequence.Name.Equivalence.approximationEquivalent_toNamed
          (first.parameter.tail_equivalent firstFloor).symm)

/-- The trace base retains the original second parameter name without replacing that inverse query cache. -/
def base_equivalent
    (trace : ParameterTrace actualCharts actualComponent actualData payment factor bounds
      firstInput secondInput first second firstFloor secondFloor) :
    NamedEquivalent trace.val.baseApproximation.toNamed second.parameter.toApproximation.toNamed :=
  (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq trace.val.baseApproximation
      (second.parameter.tail secondFloor).toApproximation (fun index => (trace.property index).2.1))).trans
        (Sequence.Name.Equivalence.approximationEquivalent_toNamed
          (second.parameter.tail_equivalent secondFloor).symm)

end ParameterTrace

end InverseSamples

end ParameterTraces

end InverseDerivatives

end Charts.Infinity.RootProducts.ComponentCoordinates

end Purelib.Curves.Superelliptic
