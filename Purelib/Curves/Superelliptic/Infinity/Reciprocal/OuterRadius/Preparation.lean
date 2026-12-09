module

public import Purelib.Curves.Superelliptic.Infinity.Reciprocal.Preparation
import Purelib.Data.List.Membership
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.List.OfFn.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius
import Purelib.RootIsolation.Power.Track.Value
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.InverseModel
import Purelib.Tactic.Ring

/-! Retained common outer-radius preparations and their scalar cache readings. -/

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
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive (ValuePreparation InversePreparation)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Riemann.Normalization
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods (ObservationNeighborhood)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension}

namespace ReciprocalPreparation

variable {charts : ComponentCoordinates prepared} {rows : curve.RowPolynomials coefficients} {start : Nat}

namespace OuterRadius

/-- The ordered saved half-seed radii and optional supplied movement widths.

The defining list preserves every original component occurrence. Sharing
this exact field type keeps its optional-list match identical in the
outer payment and its readback.
-/
@[expose] def Radii (retained : ReciprocalPreparation charts rows start)
    (extra : Option (List Fraction.Rational)) : Type :=
  {values : List Fraction.Rational // values =
    match extra with
    | none => List.ofFn (fun component : Fin prepared.components.components.length =>
        (retained.seed component).radiusData.val / 2)
    | some widths => List.ofFn (fun component : Fin prepared.components.components.length =>
        (retained.seed component).radiusData.val / 2) ++ widths}

namespace Radii

/-- The same retained radius list has minimum strictly below every original seed radius. -/
theorem minimum_lt_seed {retained : ReciprocalPreparation charts rows start}
    {extra : Option (List Fraction.Rational)} (values : Radii retained extra)
    (component : Fin prepared.components.components.length) :
    Rat.List.Minimum.positiveMinimum values.val < (retained.seed component).radiusData.val := by
  have member : (retained.seed component).radiusData.val / 2 ∈ values.val :=
    Eq.mpr (congrArg (fun radii : List Fraction.Rational =>
      (retained.seed component).radiusData.val / 2 ∈ radii) values.property)
      (by
        cases extra with
        | none => exact Data.List.OfFn.Basic.mem_ofFn.mpr ⟨component, rfl⟩
        | some widths =>
            exact Data.List.Membership.mem_append.mpr
              (Or.inl (Data.List.OfFn.Basic.mem_ofFn.mpr ⟨component, rfl⟩)))
  exact (Rat.List.Minimum.positiveMinimum_le_of_mem member).trans_lt
    (Field.half_lt_self (retained.seed component).radiusData.property.1)

end Radii

end OuterRadius

/-- The saved component seed radii, optional actual movement widths and one outer affine radius paying all of them.

The seed prefix keeps the original component order. The absent extra list
reduces to that original prefix, while an actual supplied list follows it.
The minimum and quarter-power target are computed once, before the grid.
Only exact dependent pairs are added; every seed remains the original saved
inverse preparation, including components of degree-one curves.
-/
@[expose] def OuterRadius (retained : ReciprocalPreparation charts rows start)
    (extra : Option (List Fraction.Rational) := none) : Type :=
  (radii : OuterRadius.Radii retained extra) ×
  (power : {value : Nat // value = curve.infinityBasePower ∧ 0 < value}) ×
  (inner : {value : Fraction.Rational // value = Rat.List.Minimum.positiveMinimum radii.val ∧ 0 < value}) ×
  (target : {value : Fraction.Rational // value = (inner.val ^ 2) ^ power.val / 4 ∧ 0 < value}) ×
    {radius : Fraction.Rational //
      radius = max (Bounds.RootRadius.denseLargeSquareRadius curve.polynomial) (1 + target.val⁻¹) ∧
      Bounds.RootRadius.denseLargeSquareRadius curve.polynomial ≤ radius ∧
      1 ≤ radius ∧ 1 ≤ radius * target.val}

/-- The original minimum, positive-power target and affine radius from actual supplied radii and polynomial values. -/
private def RadiusValues (polynomial : CoefficientPolynomial) (radii : List Fraction.Rational) (power : Nat) :=
  (inner : {value : Fraction.Rational // value = Rat.List.Minimum.positiveMinimum radii ∧ 0 < value}) ×
    (target : {value : Fraction.Rational // value = (inner.val ^ 2) ^ power / 4 ∧ 0 < value}) ×
      {radius : Fraction.Rational //
        radius = max (Bounds.RootRadius.denseLargeSquareRadius polynomial) (1 + target.val⁻¹) ∧
        Bounds.RootRadius.denseLargeSquareRadius polynomial ≤ radius ∧
        1 ≤ radius ∧ 1 ≤ radius * target.val}

/-- Compute the original scalar radius sequence once from the same actual list, power and polynomial.

The minimum and its target precede the root-radius computation, preserving
the original numerical order. Both seed-only and additional-width producers
use this operation without computing a discarded old target or radius.
-/
private def prepareRadiusValues (polynomial : CoefficientPolynomial) (radii : List Fraction.Rational)
    (radiiPositive : ∀ radius ∈ radii, 0 < radius) (power : Nat) : RadiusValues polynomial radii power := by
  let inner := Rat.List.Minimum.positiveMinimum radii
  have innerPositive : 0 < inner := Rat.List.Minimum.positiveMinimum_pos radii radiiPositive
  let target := (inner ^ 2) ^ power / 4
  have targetPositive : 0 < target :=
    Field.div_pos_direct
      (Arithmetic.pow_pos_direct (Arithmetic.pow_pos_direct innerPositive 2) power) (by decide)
  let rootRadius := Bounds.RootRadius.denseLargeSquareRadius polynomial
  let radius := max rootRadius (1 + target⁻¹)
  have radiusRoot : rootRadius ≤ radius := Basic.le_max_left _ _
  have radiusOne : 1 ≤ radius :=
    (Bounds.RootRadius.one_le_denseLargeSquareRadius polynomial).trans radiusRoot
  have inverseLe : target⁻¹ ≤ 1 + target⁻¹ := by
    have added := Arithmetic.add_le_add_direct (show (0 : Fraction.Rational) ≤ 1 by decide)
      (Basic.le_refl target⁻¹)
    exact (show target⁻¹ = 0 + target⁻¹ by ring1).trans_le added
  have payment : 1 ≤ radius * target :=
    (Fraction.Field.inv_mul_cancel target targetPositive.ne').symm.trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct inverseLe targetPositive.le).trans
        (Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_right _ _) targetPositive.le))
  exact ⟨⟨inner, rfl, innerPositive⟩, ⟨target, rfl, targetPositive⟩,
    ⟨radius, rfl, radiusRoot, radiusOne, payment⟩⟩

/-- Compute one radius from the actual saved component seeds before preparing a source grid.

The actual curve and product preparation are value arguments. The component
count and every seed radius are read from those retained values once. The
same minimum pays all components; its positive-power target also covers the
genuine reciprocal case when the divided base power equals one.
-/
def prepareOuterRadius (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (start : Nat)
    (retained : ReciprocalPreparation charts rows start) : OuterRadius retained := by
  let componentCount := prepared.components.components.length
  let radii := List.ofFn (fun component : Fin componentCount =>
    (retained.seed component).radiusData.val / 2)
  have radiiPositive : ∀ radius ∈ radii, 0 < radius := by
    intro radius member
    rcases Data.List.OfFn.Basic.mem_ofFn.mp member with ⟨component, same⟩
    exact same ▸ Field.div_pos_direct (retained.seed component).radiusData.property.1 (by decide)
  let power := curve.infinityBasePower
  let values := prepareRadiusValues curve.polynomial radii radiiPositive power
  exact ⟨⟨radii, rfl⟩, ⟨power, rfl, curve.infinityBasePower_pos⟩, values⟩

/-- Compute one common outer radius from the same seed radii and supplied additional positive widths.

The seed prefix retains the original component order. The SAME supplied
width list is appended once before the original scalar minimum/target
operation; every seed and every extra width is therefore paid by one radius.
-/
def prepareOuterRadiusWithWidths (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (start : Nat)
    (retained : ReciprocalPreparation charts rows start) (widths : List Fraction.Rational)
    (widthsPositive : ∀ width ∈ widths, 0 < width) : OuterRadius retained (some widths) := by
  let componentCount := prepared.components.components.length
  let seeds := List.ofFn (fun component : Fin componentCount => (retained.seed component).radiusData.val / 2)
  have seedsPositive : ∀ radius ∈ seeds, 0 < radius := by
    intro radius member
    rcases Data.List.OfFn.Basic.mem_ofFn.mp member with ⟨component, same⟩
    exact same ▸ Field.div_pos_direct (retained.seed component).radiusData.property.1 (by decide)
  let radii := seeds ++ widths
  have radiiPositive : ∀ radius ∈ radii, 0 < radius := by
    intro radius member
    cases Data.List.Membership.mem_append.mp member with
    | inl retained => exact seedsPositive radius retained
    | inr retained => exact widthsPositive radius retained
  let power := curve.infinityBasePower
  let values := prepareRadiusValues curve.polynomial radii radiiPositive power
  exact ⟨⟨radii, rfl⟩, ⟨power, rfl, curve.infinityBasePower_pos⟩, values⟩

end ReciprocalPreparation

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates
