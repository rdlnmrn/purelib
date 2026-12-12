module

import Purelib.Polynomial.Dense.Gaussian.PowerSum.Envelope

public import Purelib.Curves.Superelliptic.Infinity.Reciprocal.Preparation
import Purelib.Roots.Power.Track.Value
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Differentials.Polynomial.Infinity.Value
import Purelib.Polynomial.Dense.Gaussian.PowerSum
import Purelib.Roots.Power.Track.Neighborhood.Coordinates.Progressive.InverseModel
import Purelib.Integration.InverseModel.InverseModelDerivativeBounds
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Tactic.Ring

open Purelib.Integration.InverseModel

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

/-! Mixed polynomial values, named coefficients and primitive error bounds of the same retained component Models. -/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational
open Purelib.Roots
open Purelib.Roots.Power.Track.Neighborhood.Coordinates.Progressive (ValuePreparation InversePreparation)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Curves.Hyperelliptic.Readings.PreparedObservationNeighborhoods (ObservationNeighborhood)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension}

namespace ReciprocalPreparation

variable {charts : ComponentCoordinates prepared} {rows : curve.RowPolynomials coefficients} {start : Nat}

/-- The same three-field generic mixed primitive indexed by the original saved component Model and weighted rows. -/
@[expose] def Mixed (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) (index : Nat) : Type :=
  PowerSum.MixedPrimitive retained.weighted.val (retained.seed component).model
    retained.constants.inverse retained.constants.inverse_eq index

/-- Refine the SAME saved Model once, then retain one full mixed polynomial and its original DensePrimitive. -/
def prepareMixed (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) (index : Nat) : retained.Mixed component index :=
  PowerSum.prepareMixedPrimitive retained.polynomial.val retained.polynomial.property retained.weighted.val
    (retained.seed component).model retained.constants.inverse retained.constants.inverse_eq index

/-- The original prepared mixed primitive has the literal antiderivative of the retained polynomial. -/
theorem prepareMixed_value_eq (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) (index : Nat) :
    let mixed := retained.prepareMixed component index
    mixed.primitive.value = Purelib.Polynomial.Dense.Gaussian.Antiderivative.denseAntiderivative mixed.polynomial := by
  exact PowerSum.prepareMixedPrimitive_value_eq retained.polynomial.val retained.polynomial.property
    retained.weighted.val (retained.seed component).model retained.constants.inverse
    retained.constants.inverse_eq index

/-- The saved origin unit agrees with the SAME original leading-root product reading of its actual component. -/
def origin_unit_equivalent (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) :
    NamedEquivalent (retained.get component).unit.unit.name
      (prepared.reading (baseLabel prepared component)).name :=
  (retained.get component).unit.equivalent.symm.trans (charts.origin_equivalent component)

/-- The actual point-unit pair and complete named coefficient retained before any row callback. -/
@[expose] def PointCoefficient (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) (point : Canonical)
    (inside : (charts.coordinates component).box.Contains point)
    (output : (charts.coordinates component).Progressive (GeometricApproximation.exact point)
      (fun _ => inside)) : Type 1 :=
  (value : ValuePreparation.PreparedValue retained.floor output) ×
    retained.weighted.Value point value.unit value.apart

/-- Prepare the same actual point unit once, then its full original ordered weighted coefficient. -/
def preparePointCoefficient (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) (point : Canonical)
    (inside : (charts.coordinates component).box.Contains point)
    (output : (charts.coordinates component).Progressive (GeometricApproximation.exact point) (fun _ => inside)) :
    retained.PointCoefficient component point inside output :=
  let value := ValuePreparation.prepareValue retained.floor output
  let coefficient := retained.weighted.prepareValue point value.unit value.apart
  ⟨value, coefficient⟩

/-- Use the SAME retained origin unit for the zero-parameter coefficient; no division preparation is repeated. -/
def prepareOriginCoefficient (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) :
    retained.PointCoefficient component charts.site.val.center (charts.coordinates component).center_inside
      (charts.origin component) :=
  let entry := retained.get component
  let coefficient := retained.weighted.prepareValue charts.site.val.center entry.1.unit entry.1.apart
  ⟨entry.1, coefficient⟩

/-- The actual output agrees operationally with the SAME division-safe unit consumed by every named coefficient row. -/
def PointCoefficient.output_equivalent {retained : ReciprocalPreparation charts rows start}
    {component : Fin prepared.components.components.length} {point : Canonical}
    {inside : (charts.coordinates component).box.Contains point}
    {output : (charts.coordinates component).Progressive (GeometricApproximation.exact point) (fun _ => inside)}
    (coefficient : retained.PointCoefficient component point inside output) :
    NamedEquivalent output.value.name coefficient.1.unit.name := coefficient.1.equivalent

/-- Consume an actual identical coefficient vector when constructing the original full-index named comparison. -/
private def coefficientEquivalentAt (actualCoefficients : GaussianVector curve.differentialDimension)
    (same : actualCoefficients = coefficients) {weighted : rows.InfinityRows} {point : Canonical}
    {unit : CoherentNamed} {apart : Name.Basic.Named.Apart unit.name}
    (value : weighted.Value point unit apart) :
    NamedEquivalent value.name.name (curve.infinityCoefficientCombination coefficients point unit apart).name := by
  cases same
  exact value.equivalent_combination

/-- The stored coefficient retains every original legal index at the SAME saved point-unit pair. -/
def PointCoefficient.coefficient_equivalent {retained : ReciprocalPreparation charts rows start}
    {component : Fin prepared.components.components.length} {point : Canonical}
    {inside : (charts.coordinates component).box.Contains point}
    {output : (charts.coordinates component).Progressive (GeometricApproximation.exact point) (fun _ => inside)}
    (coefficient : retained.PointCoefficient component point inside output) :
    NamedEquivalent coefficient.2.name.name
      (curve.infinityCoefficientCombination coefficients point coefficient.1.unit coefficient.1.apart).name :=
  coefficientEquivalentAt retained.coefficientValues.val retained.coefficientValues.property coefficient.2

/-- The original primitive payment and division floor retain the SAME clipped observation quadrance. -/
theorem payment_lower_eq (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) :
    (retained.payment component).1.val = retained.lower.val := by
  have scalar : retained.bound.val / 4 = charts.site.val.denominatorValue / 16 := by
    rw [retained.bound.property.1]
    have four : (4 : Fraction.Rational) ≠ 0 :=
      (Fraction.Cast.Order.natCast_pos_direct (n := 4) (by decide)).ne'
    have sixteen : (16 : Fraction.Rational) ≠ 0 :=
      (Fraction.Cast.Order.natCast_pos_direct (n := 16) (by decide)).ne'
    apply Fraction.Field.mul_right_cancel_of_ne (c := (16 : Fraction.Rational)) sixteen
    calc
      _ = (((charts.site.val.denominatorValue / 4) / 4) * 4) * 4 := by ring1
      _ = (charts.site.val.denominatorValue / 4) * 4 :=
        congrArg (fun actual : Fraction.Rational => actual * 4)
          (Fraction.Field.div_mul_cancel_of_ne _ _ four)
      _ = charts.site.val.denominatorValue := Fraction.Field.div_mul_cancel_of_ne _ _ four
      _ = (charts.site.val.denominatorValue / 16) * 16 :=
        (Fraction.Field.div_mul_cancel_of_ne _ _ sixteen).symm
  exact (retained.payment component).1.property.1.trans
    ((congrArg (fun bound : Fraction.Rational => min 1 bound) scalar).trans retained.lower.property.1.symm)

/-- The actual full mixed polynomial has a uniform bound against the SAME later saved reciprocal-unit reading. -/
theorem mixed_reading_error (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) (index : Nat)
    (mixed : retained.Mixed component index)
    {input : GeometricApproximation}
    {inside : ∀ stage, (charts.coordinates component).box.Contains (input.sample stage)}
    (output : (charts.coordinates component).Progressive input inside)
    (stage : Nat) (later : (retained.request component).stage ≤ stage)
    (pointInside : (retained.seed component).domain.Contains (input.sample stage)) :
    normSq (mixed.polynomial.eval (input.sample stage) -
      sumFin (fun row => (retained.weighted.val row).eval (input.sample stage) *
        ((output.geometric.sample stage)⁻¹) ^ (row.val + 1))) ≤
      (retained.payment component).2.2.val *
        ((quarterRadius (retained.constants.allowance / 4) index + 64 * normSq retained.constants.inverse *
          (quarterRadius 1 stage / retained.bound.val)) / normSq (output.geometric.sample stage)) := by
  let seed := retained.seed component
  let bounds := retained.payment component
  let point := input.sample stage
  let root := output.geometric.sample stage
  have seedLater : seed.2.1.stage ≤ stage := (retained.request component).lower.trans later
  have floorLater : retained.floor.val ≤ stage :=
    ((Data.Nat.Order.le_max_left retained.floor.val start).trans seed.2.1.lower).trans seedLater
  have lower : bounds.1.val ≤ normSq root := (retained.payment_lower_eq component).trans_le
    (retained.lower.property.1.trans_le (ValuePreparation.sample_lower (coordinates := charts.coordinates component)
      retained.floor output stage floorLater))
  have positive : 0 < normSq root := bounds.1.property.2.trans_le lower
  have nonzero : root ≠ 0 := by
    intro zero
    exact (lt_irrefl 0 (positive.trans_eq ((congrArg normSq zero).trans Gaussian.Norm.Basic.normSq_zero))).elim
  have rootInverseBound : normSq (root⁻¹) ≤ bounds.2.1.val := by
    have inverseNorm : normSq (root⁻¹) = 1 / normSq root := by
      have original := Gaussian.Basic.Canonical.normSq_inv root nonzero
      have scalar : normSq (root⁻¹) = (normSq root)⁻¹ := by
        simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using original
      exact scalar.trans (by rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul])
    have divided := Field.div_le_div_of_nonneg_left_direct (by decide : (0 : Fraction.Rational) ≤ 1)
      bounds.1.property.2 lower
    exact inverseNorm.trans_le (divided.trans ((Basic.le_max_right _ _).trans_eq bounds.2.1.property.1.symm))
  have modelBound : normSq (mixed.model.value.eval point) ≤ bounds.2.1.val := by
    have original := InverseModelDerivativeBounds.Model.power_value_le (retained.clearance component)
      mixed.model pointInside
    have clearanceBound : (retained.clearance component).bound = retained.bound.val :=
      retained.clearance_bound component
    have canonicalBound := original.trans_eq
      (congrArg (fun bound : Fraction.Rational => 1 + 4 / bound) clearanceBound)
    have scalar : normSq (mixed.model.value.eval point) ≤ 1 + 4 / retained.bound.val :=
      (Gaussian.Norm.Basic.normSq_eq_canonical _).trans_le canonicalBound
    exact scalar.trans ((Basic.le_max_left _ _).trans_eq bounds.2.1.property.1.symm)
  have inverseError := seed.refine_reading_error retained.lower.property.1 retained.lower.property.2
    (retained.get component).slope.property.1 (retained.get component).slope.property.2.le
    (retained.get component).margin.property.1 (retained.get component).margin.property.2
    retained.constants rfl retained.bound.val retained.bound.property.1
    (retained.request component) output stage later pointInside index
  have actualModel := congrArg (fun model : InverseRootPolynomial.Model
    (curve.infinityPolynomial curve.infinityBasePower) seed.domain curve.rootDegree =>
      normSq (model.value.eval point - root⁻¹)) mixed.1.property
  have actualError := actualModel.trans_le inverseError
  have combined := PowerSum.error retained.weighted.val mixed.model.value seed.domain bounds.2.1.val
    bounds.2.1.property.2 bounds.2.2.val bounds.2.2.property.1 point root⁻¹ pointInside modelBound rootInverseBound
  exact (congrArg (fun polynomial : CoefficientPolynomial => normSq (polynomial.eval point -
    sumFin (fun row => (retained.weighted.val row).eval point * (root⁻¹) ^ (row.val + 1))))
      mixed.polynomial_eq).trans_le
        (combined.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct actualError bounds.2.2.property.2))

/-- The SAME original mixed DensePrimitive has its automatic full-coefficient increment bound on the saved domain. -/
theorem primitive_increment_error (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) (index : Nat)
    (mixed : retained.Mixed component index)
    {input : GeometricApproximation}
    {inside : ∀ stage, (charts.coordinates component).box.Contains (input.sample stage)}
    (output : (charts.coordinates component).Progressive input inside)
    (stage : Nat) (later : (retained.request component).stage ≤ stage)
    (pointInside : (retained.seed component).domain.Contains (input.sample stage))
    (finish : Canonical) (finishInside : (retained.seed component).domain.Contains finish) :
    normSq (mixed.primitive.value.eval finish - mixed.primitive.value.eval (input.sample stage) -
      (sumFin (fun row => (retained.weighted.val row).eval (input.sample stage) *
        ((output.geometric.sample stage)⁻¹) ^ (row.val + 1))) * (finish - input.sample stage)) ≤
      2 * (mixed.primitive.remainderBound * normSq (finish - input.sample stage) ^ 2 +
        ((retained.payment component).2.2.val *
          ((quarterRadius (retained.constants.allowance / 4) index + 64 * normSq retained.constants.inverse *
            (quarterRadius 1 stage / retained.bound.val)) / normSq (output.geometric.sample stage))) *
          normSq (finish - input.sample stage)) :=
  mixed.primitive.increment_bound_of_coefficient_error pointInside finishInside
    (retained.mixed_reading_error component index mixed output stage later pointInside)

end ReciprocalPreparation

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates
