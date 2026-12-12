module

public import Purelib.Roots.Power.Track.Neighborhood.Coordinates.Progressive.Value
import Purelib.Approximation.InverseRootPolynomial.Seed
public import Purelib.Roots.Continuation.InverseRootComparison.Power
public import Purelib.Polynomial.Clearance.Box.Region
import Purelib.Geometry.Rational.Box.Square.Centered
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-!
# Reciprocal models of one retained progressive power sheet

One original exact-center output supplies the paid reciprocal anchor.
The same original coordinate source compares every nearby cached reading
to that anchor before the original reciprocal-power refinements run.
The polynomial may be constant: its positive root degree and nonzero
observation are the existing power-sheet parents.
-/

public section

namespace Purelib.Roots.Power.Track.Neighborhood.Coordinates.Progressive

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.Roots
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Rational.Geometric
open Purelib.Curves.Hyperelliptic.Readings.PreparedObservationNeighborhoods
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_nonneg)

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {degree : Nat.Positive.RootDegree} {count : Nat} {site : ObservationNeighborhood polynomial count}
  {ambient : Box} {track : Power.Track (polynomial.eval site.center) degree ambient}
  {neighborhood : Neighborhood polynomial degree site track}
  {coordinates : Coordinates neighborhood}

/-- Every original output reading beyond the supplied division floor retains its clipped observation lower bound. -/
theorem ValuePreparation.sample_lower (floor : ValuePreparation coordinates)
    {input : GeometricApproximation} {inside : ∀ index, coordinates.box.Contains (input.sample index)}
    (samples : Progressive coordinates input inside) (index : Nat) (later : floor.val ≤ index) :
    min 1 (site.denominatorValue / 16) ≤ normSq (samples.geometric.sample index) := by
  have lower := (floor.retained samples).sample_lower (floor.possibleApart samples) index
  have clamped : max floor.val index = index :=
    (Data.Nat.Order.max_eq_natMax _ _).trans (Nat.max_eq_right later)
  change min 1 (site.denominatorValue / 16) ≤
    normSq ((floor.retained samples).sample index) at lower
  exact lower.trans_eq (congrArg (fun actual : Canonical => normSq actual)
    ((floor.retained_sample samples index).trans (congrArg samples.geometric.sample clamped)))

/-- The actual once-prepared division name and its apartness for one supplied saved Progressive family. -/
@[expose] def ValuePreparation.PreparedValue (floor : ValuePreparation coordinates)
    {input : GeometricApproximation} {inside : ∀ index, coordinates.box.Contains (input.sample index)}
    (samples : Progressive coordinates input inside) : Type 1 :=
  {value : (name : Name.Coherent.CoherentNamed) × Name.Basic.Named.Apart name.name //
    value = ⟨floor.value samples, floor.apart samples⟩}

/-- Bind the original division-safe name and its same apartness once before coefficient-row callbacks. -/
def ValuePreparation.prepareValue (floor : ValuePreparation coordinates)
    {input : GeometricApproximation} {inside : ∀ index, coordinates.box.Contains (input.sample index)}
    (samples : Progressive coordinates input inside) : floor.PreparedValue samples :=
  let unit := floor.value samples
  let apart := floor.apart samples
  ⟨⟨unit, apart⟩, rfl⟩

namespace ValuePreparation.PreparedValue

variable {floor : ValuePreparation coordinates} {input : GeometricApproximation}
  {inside : ∀ index, coordinates.box.Contains (input.sample index)}
  {samples : Progressive coordinates input inside}

/-- Read the same actual saved division name. -/
@[expose] def unit (value : floor.PreparedValue samples) : Name.Coherent.CoherentNamed := value.val.1

/-- Read whole-ball apartness for that same actual saved name. -/
@[expose] def apart (value : floor.PreparedValue samples) : Name.Basic.Named.Apart value.unit.name := value.val.2

/-- The same actual Progressive program agrees with the original division-safe name retained here. -/
def equivalent (value : floor.PreparedValue samples) :
    Equivalence.NamedEquivalent samples.value.name value.unit.name :=
  (floor.equivalent samples).transport rfl
    (congrArg (fun actual : (name : Name.Coherent.CoherentNamed) × Name.Basic.Named.Apart name.name =>
      actual.1.name) value.property).symm

end ValuePreparation.PreparedValue

/-- The scalar payment giving the original reciprocal seed its residual ceiling. -/
@[expose] def seedTarget (power : Nat) (lower ceiling : Fraction.Rational) : Fraction.Rational :=
  ceiling * lower ^ power / 4

/-- The scalar squared-distance payment for the same original root reading. -/
@[expose] def readingTarget (lower allowance : Fraction.Rational) : Fraction.Rational :=
  lower * allowance / 4

/-- One request pays the seed residual and both independent temporal errors in the original reading comparison. -/
@[expose] def temporalTarget (power : Nat) (lower ceiling allowance margin : Fraction.Rational) : Fraction.Rational :=
  min (seedTarget power lower ceiling) (readingTarget lower allowance * margin / 64)

/-- One spatial payment pays the seed residual and the remaining original reading error. -/
@[expose] def spatialTarget (power : Nat) (lower ceiling allowance margin : Fraction.Rational) : Fraction.Rational :=
  min (seedTarget power lower ceiling) (readingTarget lower allowance * margin / 32)

section

variable (polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
  {degree : Nat.Positive.RootDegree} {count : Nat} {site : ObservationNeighborhood polynomial count}
  {ambient : Box} {track : Power.Track (polynomial.eval site.center) degree ambient}
  {neighborhood : Neighborhood polynomial degree site track}

/-- Observed center anchor, reciprocal and constant-value inverse-root Model on a centered box. -/
structure InverseModelTail (polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    (center : Canonical) (radius : Fraction.Rational) (radiusPos : 0 < radius)
    (degree : Nat.Positive.RootDegree) (observed : Canonical)
    (lower ceiling : Fraction.Rational) : Type where
  /-- The observed center anchor at the paid request stage and its lower quadrance bound. -/
  anchorData : {value : Canonical // value = observed ∧ lower ≤ normSq value}
  /-- The reciprocal of the observed center anchor. -/
  inverseData : {value : Canonical // value = anchorData.val⁻¹}
  /-- The retained original inverse-root Model and its constant-value and ceiling equalities. -/
  modelData : {model : InverseRootPolynomial.Model polynomial
    (Box.Square.Centered.Affine.centeredSquare center radius radiusPos.le) degree //
    model.value = Dense.Basic.DensePolynomial.constant inverseData.val ∧ model.bound = ceiling}

/-- The retained radius, exact request, anchor, reciprocal and original Model for one saved center output.

The scalar arguments are actual values prepared before entry callbacks.
The original division floor, exact-center family and coordinate source
remain indices; this alias introduces no new nominal model.
-/
@[expose] def InversePreparation
    (coordinates : Coordinates neighborhood) (floor : ValuePreparation coordinates)
    (centerSamples : Progressive coordinates (GeometricApproximation.exact site.center)
      (fun _ => coordinates.center_inside))
    (lower ceiling allowance slope margin : Fraction.Rational) (start : Nat) : Type :=
  (radiusData : {value : Fraction.Rational // 0 < value ∧ value ≤ coordinates.radius ∧
    slope * (2 * value ^ 2) ≤ spatialTarget degree.value lower ceiling allowance margin}) ×
  (request : Search.Selection 1 (max floor.val start)
    (temporalTarget degree.value lower ceiling allowance margin)) ×
  InverseModelTail polynomial site.center radiusData.val radiusData.property.1 degree
    (centerSamples.geometric.sample request.stage) lower ceiling

namespace InversePreparation

variable {coordinates : Coordinates neighborhood} {floor : ValuePreparation coordinates}
  {centerSamples : Progressive coordinates (GeometricApproximation.exact site.center)
    (fun _ => coordinates.center_inside)}
  {lower ceiling allowance slope margin : Fraction.Rational} {start : Nat}

/-- The positive seed radius and its spatial target payment bounds. -/
@[expose] def radiusData (prepared : InversePreparation polynomial coordinates floor centerSamples
    lower ceiling allowance slope margin start) := prepared.1

/-- The retained finite temporal residual search selection. -/
@[expose] def request (prepared : InversePreparation polynomial coordinates floor centerSamples
    lower ceiling allowance slope margin start) := prepared.2.1

/-- The observed center anchor at the paid request stage and its lower quadrance bound. -/
@[expose] def anchorData (prepared : InversePreparation polynomial coordinates floor centerSamples
    lower ceiling allowance slope margin start) := prepared.2.2.anchorData

/-- The reciprocal of the observed center anchor. -/
@[expose] def inverseData (prepared : InversePreparation polynomial coordinates floor centerSamples
    lower ceiling allowance slope margin start) := prepared.2.2.inverseData

/-- The retained original inverse-root Model and its constant-value and ceiling equalities. -/
@[expose] def modelData (prepared : InversePreparation polynomial coordinates floor centerSamples
    lower ceiling allowance slope margin start) := prepared.2.2.modelData

end InversePreparation

end

/-- Read the original Model and all its retained numerical and polynomial caches. -/
@[expose] def InversePreparation.model
    {floor : ValuePreparation coordinates}
    {centerSamples : Progressive coordinates (GeometricApproximation.exact site.center)
      (fun _ => coordinates.center_inside)}
    {lower ceiling allowance slope margin : Fraction.Rational} {start : Nat}
    (prepared : InversePreparation polynomial coordinates floor centerSamples
      lower ceiling allowance slope margin start) :=
  prepared.modelData.val

/-- Construct one original reciprocal Model from the actual supplied center family and scalar payments.

The balanced polynomial, division floor and actual unit output are values.
No polynomial-degree assumption or curve reconstruction is used; the
same positive root degree applies even when the polynomial is constant.
-/
def prepareInverse (polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    {degree : Nat.Positive.RootDegree} {count : Nat} {site : ObservationNeighborhood polynomial count}
    {ambient : Box} {track : Power.Track (polynomial.eval site.center) degree ambient}
    {neighborhood : Neighborhood polynomial degree site track}
    (coordinates : Coordinates neighborhood) (floor : ValuePreparation coordinates)
    (centerSamples : Progressive coordinates (GeometricApproximation.exact site.center)
      (fun _ => coordinates.center_inside))
    (lower : Fraction.Rational) (lower_eq : lower = min 1 (site.denominatorValue / 16))
    (lowerPositive : 0 < lower)
    (ceiling : Fraction.Rational) (ceiling_eq : ceiling = InverseRootPolynomial.Power.threshold degree)
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (slope : Fraction.Rational)
    (slope_eq : slope = Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial coordinates.box)
    (slopePositive : 0 < slope) (margin : Fraction.Rational) (marginPositive : 0 < margin)
    (start : Nat) : InversePreparation polynomial coordinates floor centerSamples
      lower ceiling allowance slope margin start := by
  let temporal := temporalTarget degree.value lower ceiling allowance margin
  let spatial := spatialTarget degree.value lower ceiling allowance margin
  have ceilingPositive : 0 < ceiling := ceiling_eq.symm ▸ InverseRootPolynomial.Power.threshold_positive degree
  have seedPositive : 0 < seedTarget degree.value lower ceiling := Field.div_pos_direct
    (Arithmetic.mul_pos_direct ceilingPositive (Arithmetic.pow_pos_direct lowerPositive degree.value)) (by decide)
  have readingPositive : 0 < readingTarget lower allowance := Field.div_pos_direct
    (Arithmetic.mul_pos_direct lowerPositive allowancePositive) (by decide)
  have temporalPositive : 0 < temporal := Basic.lt_min seedPositive (Field.div_pos_direct
    (Arithmetic.mul_pos_direct readingPositive marginPositive)
    (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)))
  have spatialPositive : 0 < spatial := Basic.lt_min seedPositive (Field.div_pos_direct
    (Arithmetic.mul_pos_direct readingPositive marginPositive)
    (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide)))
  let radius := InverseRootPolynomial.Power.seedRadius coordinates.radius spatial slope
  have radiusPositive := InverseRootPolynomial.Power.seedRadius_positive
    coordinates.radius_positive spatialPositive slopePositive.le
  have radiusBound := (InverseRootPolynomial.Power.seedRadius_bounds coordinates.radius spatial slope).1
  have radiusPayment := InverseRootPolynomial.Power.seedRadius_payment
    coordinates.radius_positive spatialPositive slopePositive.le
  let box := Box.Square.Centered.Affine.centeredSquare site.center radius radiusPositive.le
  have refines : box.Refines coordinates.box :=
    ⟨Arithmetic.sub_le_sub_left_direct radiusBound _,
      Arithmetic.add_le_add_direct (Basic.le_refl site.center.re) radiusBound,
      Arithmetic.sub_le_sub_left_direct radiusBound _,
      Arithmetic.add_le_add_direct (Basic.le_refl site.center.im) radiusBound⟩
  let request := Search.Selection.build 1 (by decide) (max floor.val start) temporal temporalPositive
  let anchor := centerSamples.geometric.sample request.stage
  let inverse := anchor⁻¹
  have floorLater : floor.val ≤ request.stage :=
    (Data.Nat.Order.le_max_left floor.val start).trans request.lower
  have anchorLower : lower ≤ normSq anchor := lower_eq.trans_le
    (floor.sample_lower centerSamples request.stage floorLater)
  have residual : normSq (anchor ^ degree.value - polynomial.eval site.center) ≤ quarterRadius 1 request.stage :=
    centerSamples.sample_power_residual request.stage
  have small : ∀ point, box.Contains point →
      normSq (1 - polynomial.eval point * inverse ^ degree.value) ≤ ceiling := by
    intro point inside
    have pointInside := refines.contains inside
    have variation := Dense.Gaussian.Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound polynomial
      pointInside coordinates.center_inside
    have variationPaid : normSq (polynomial.eval point - polynomial.eval site.center) ≤
        slope * normSq (point - site.center) := variation.trans_eq
      (congrArg (fun actual => actual * normSq (point - site.center)) slope_eq).symm
    have upper := InverseRootPolynomial.Power.inverse_seed_residual_le degree.value anchor inverse
      (polynomial.eval point) (polynomial.eval site.center) rfl lower (quarterRadius 1 request.stage)
      (slope * normSq (point - site.center)) lowerPositive anchorLower residual variationPaid
    have spatialPaid : slope * normSq (point - site.center) ≤ seedTarget degree.value lower ceiling :=
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Box.Square.Centered.centeredSquare_normSq_sub_center_le site.center radiusPositive.le inside)
        slopePositive.le).trans radiusPayment).trans (Basic.min_le_left _ _)
    have temporalPaid : quarterRadius 1 request.stage ≤ seedTarget degree.value lower ceiling :=
      (request.allowance_eq.symm.trans_le request.accurate.le).trans (Basic.min_le_left _ _)
    have payment := Field.divide_mono
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct temporalPaid spatialPaid) (by decide : (0 : Fraction.Rational) ≤ 2))
      (Arithmetic.pow_pos_direct lowerPositive degree.value)
    have scalar : 2 * (seedTarget degree.value lower ceiling + seedTarget degree.value lower ceiling) /
        lower ^ degree.value = ceiling := by
      unfold seedTarget
      apply Fraction.Field.mul_right_cancel_of_ne (c := lower ^ degree.value)
        (Arithmetic.pow_pos_direct lowerPositive degree.value).ne'
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.pow_pos_direct lowerPositive degree.value).ne']
      exact (show 2 * (ceiling * lower ^ degree.value / 4 + ceiling * lower ^ degree.value / 4) =
        (ceiling * lower ^ degree.value / 4) * 4 by ring1).trans
          (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
    exact upper.trans (payment.trans_eq scalar)
  have canonicalSmall : ∀ point, box.Contains point →
      Gaussian.Basic.Canonical.normSq (1 - polynomial.eval point * inverse ^ degree.value) ≤ ceiling := by
    intro point inside
    simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using small point inside
  let model := InverseRootPolynomial.Model.ofSeedPower degree polynomial box inverse ceiling ceiling_eq canonicalSmall
  exact ⟨⟨radius, radiusPositive, radiusBound, radiusPayment⟩, request,
    ⟨⟨anchor, rfl, anchorLower⟩, ⟨inverse, rfl⟩, ⟨model,
      InverseRootPolynomial.Model.ofSeedPower_value degree polynomial box inverse ceiling ceiling_eq canonicalSmall,
      InverseRootPolynomial.Model.ofSeedPower_bound degree polynomial box inverse ceiling ceiling_eq canonicalSmall⟩⟩⟩

namespace InversePreparation

variable {floor : ValuePreparation coordinates}
  {centerSamples : Progressive coordinates (GeometricApproximation.exact site.center)
    (fun _ => coordinates.center_inside)}
  {lower ceiling allowance slope margin : Fraction.Rational} {start : Nat}

/-- The saved radius defines the actual smaller parameter box of the original Model. -/
@[expose] def domain
    (prepared : InversePreparation polynomial coordinates floor centerSamples
      lower ceiling allowance slope margin start) : Box :=
  Box.Square.Centered.Affine.centeredSquare site.center prepared.radiusData.val prepared.radiusData.property.1.le

/-- The saved smaller domain refines the SAME original coordinate box. -/
theorem domain_refines
    (prepared : InversePreparation polynomial coordinates floor centerSamples
      lower ceiling allowance slope margin start) : prepared.domain.Refines coordinates.box :=
  ⟨Arithmetic.sub_le_sub_left_direct prepared.radiusData.property.2.1 _,
    Arithmetic.add_le_add_direct (Basic.le_refl site.center.re) prepared.radiusData.property.2.1,
    Arithmetic.sub_le_sub_left_direct prepared.radiusData.property.2.1 _,
    Arithmetic.add_le_add_direct (Basic.le_refl site.center.im) prepared.radiusData.property.2.1⟩

/-- A smaller square at the same retained centre is strictly inside this original seed domain.

The supplied centre equality and radius comparison keep the original
seed value. The existing concentric-square law supplies all four strict
bounds before the centre equality is transported.
-/
theorem centeredBox_strict_domain
    (prepared : InversePreparation polynomial coordinates floor centerSamples
      lower ceiling allowance slope margin start)
    (center : Canonical) (centerRead : center = site.center)
    {radius : Fraction.Rational} (radiusNonnegative : 0 ≤ radius)
    (radiusBound : radius < prepared.radiusData.val) :
    (Box.Square.Centered.BoxTransport.centeredBox center radius radiusNonnegative).StrictInterior
      prepared.domain := by
  have original :
      (Box.Square.Centered.BoxTransport.centeredBox site.center radius radiusNonnegative).StrictInterior
        prepared.domain :=
    Box.Square.Centered.centeredSquare_strictInterior_of_lt site.center
      radiusNonnegative prepared.radiusData.property.1.le radiusBound
  exact Eq.mp
    (congrArg (fun point : Canonical =>
      (Box.Square.Centered.BoxTransport.centeredBox point radius radiusNonnegative).StrictInterior
        prepared.domain) centerRead.symm)
    original

/-- The actual original observation center belongs to the saved reciprocal-model domain. -/
theorem center_inside
    (prepared : InversePreparation polynomial coordinates floor centerSamples
      lower ceiling allowance slope margin start) : prepared.domain.Contains site.center := by
  exact centeredBox_center site.center prepared.radiusData.property.1.le

/-- The original nonzero observation certifies the saved Model domain, even for constant polynomials. -/
def domainClearance
    (prepared : InversePreparation polynomial coordinates floor centerSamples
      lower ceiling allowance slope margin start)
    (bound : Fraction.Rational) (bound_eq : bound = site.denominatorValue / 4) :
    Clearance.Box.Region.RegionClearance polynomial prepared.domain :=
  ⟨bound, bound_eq.symm ▸ Field.div_pos_direct site.denominatorValue_positive (by decide),
    fun point inside => bound_eq.trans_le
      (neighborhood.parameter_lower (coordinates.refines_original.contains
        (prepared.domain_refines.contains inside)))⟩

/-- The original region certificate retains the supplied numerical lower bound. -/
theorem domainClearance_bound
    (prepared : InversePreparation polynomial coordinates floor centerSamples
      lower ceiling allowance slope margin start)
    (bound : Fraction.Rational) (bound_eq : bound = site.denominatorValue / 4) :
    (prepared.domainClearance bound bound_eq).bound = bound := by rfl

/-- The saved Model reads the same original retained reciprocal anchor. -/
theorem model_value
    (prepared : InversePreparation polynomial coordinates floor centerSamples
      lower ceiling allowance slope margin start) :
    prepared.model.value = Dense.Basic.DensePolynomial.constant prepared.inverseData.val :=
  prepared.modelData.property.1

/-- Every saved nearby reading is aligned with the actual seed on the same retained source branch.

The two independent stages each satisfy the same temporal request.
The original coordinate comparison supplies branch alignment; the
power residual alone is not used to select the root of unity.
-/
theorem initial_mismatch
    (prepared : InversePreparation polynomial coordinates floor centerSamples
      lower ceiling allowance slope margin start)
    (lowerPositive : 0 < lower) (allowancePositive : 0 < allowance)
    (slope_eq : slope = Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial coordinates.box)
    (slopeNonnegative : 0 ≤ slope)
    (margin_eq : margin = neighborhood.sourceSeparation.margin) (marginPositive : 0 < margin)
    {input : GeometricApproximation} {inside : ∀ index, coordinates.box.Contains (input.sample index)}
    (samples : Progressive coordinates input inside) (stage : Nat) (later : prepared.request.stage ≤ stage)
    (pointInside : prepared.domain.Contains (input.sample stage)) :
    normSq (1 - samples.geometric.sample stage * prepared.model.value.eval (input.sample stage)) ≤ allowance / 4 := by
  let tolerance := readingTarget lower allowance
  have displacement := Box.Square.Centered.centeredSquare_normSq_sub_center_le site.center
    prepared.radiusData.property.1.le pointInside
  have symmetry : normSq (site.center - input.sample stage) = normSq (input.sample stage - site.center) :=
    (congrArg normSq (show site.center - input.sample stage = -(input.sample stage - site.center) by ring1)).trans
      (Gaussian.Norm.Basic.normSq_neg _)
  have spatial : slope * normSq (site.center - input.sample stage) ≤ tolerance * margin / 32 :=
    (congrArg (fun actual => slope * actual) symmetry).trans_le
      (((Arithmetic.mul_le_mul_of_nonneg_left_direct displacement slopeNonnegative).trans
        prepared.radiusData.property.2.2).trans (Basic.min_le_right _ _))
  have firstTemporal : quarterRadius 1 prepared.request.stage ≤ tolerance * margin / 64 :=
    (prepared.request.allowance_eq.symm.trans_le prepared.request.accurate.le).trans (Basic.min_le_right _ _)
  have lastTemporal : quarterRadius 1 stage ≤ tolerance * margin / 64 :=
    (prepared.request.later_accurate later).le.trans (Basic.min_le_right _ _)
  have original := centerSamples.readings_bound samples prepared.request.stage stage
  have actual : normSq (centerSamples.geometric.sample prepared.request.stage - samples.geometric.sample stage) ≤
      16 * (slope * normSq (site.center - input.sample stage) +
        quarterRadius 1 prepared.request.stage + quarterRadius 1 stage) / margin := by
    exact original.trans_eq (by rw [GeometricApproximation.exact_sample, ← slope_eq, ← margin_eq])
  have addition := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct spatial firstTemporal) lastTemporal
  have payment := Field.divide_mono
    (Arithmetic.mul_le_mul_of_nonneg_left_direct addition (by decide : (0 : Fraction.Rational) ≤ 16)) marginPositive
  have scalar : 16 * (tolerance * margin / 32 + tolerance * margin / 64 + tolerance * margin / 64) /
      margin = tolerance := by
    apply Fraction.Field.mul_right_cancel_of_ne (c := margin) marginPositive.ne'
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ marginPositive.ne']
    have thirtyTwo : (32 : Fraction.Rational) ≠ 0 :=
      (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide)).ne'
    have sixtyFour : (64 : Fraction.Rational) ≠ 0 :=
      (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).ne'
    have first : (tolerance * margin / 32) * 64 = 2 * (tolerance * margin) := by
      calc
        _ = ((tolerance * margin / 32) * 32) * 2 := by ring1
        _ = (tolerance * margin) * 2 :=
          congrArg (fun actual : Fraction.Rational => actual * 2)
            (Fraction.Field.div_mul_cancel_of_ne _ _ thirtyTwo)
        _ = _ := by ring1
    have second : (tolerance * margin / 64) * 64 = tolerance * margin :=
      Fraction.Field.div_mul_cancel_of_ne _ _ sixtyFour
    apply Fraction.Field.mul_right_cancel_of_ne (c := (64 : Fraction.Rational)) sixtyFour
    calc
      _ = 16 * ((tolerance * margin / 32) * 64 +
          (tolerance * margin / 64) * 64 + (tolerance * margin / 64) * 64) := by ring1
      _ = 16 * (2 * (tolerance * margin) + tolerance * margin + tolerance * margin) :=
        congrArg (fun actual : Fraction.Rational => 16 * actual)
          (congrArg₂ (fun left right : Fraction.Rational => left + right)
            (congrArg₂ (fun left right : Fraction.Rational => left + right) first second) second)
      _ = _ := by ring1
  have close : normSq (prepared.anchorData.val - samples.geometric.sample stage) ≤ tolerance :=
    (congrArg (fun anchor : Canonical => normSq (anchor - samples.geometric.sample stage))
      prepared.anchorData.property.1).trans_le (actual.trans (payment.trans_eq scalar))
  have anchorPositive : 0 < normSq prepared.anchorData.val :=
    lowerPositive.trans_le prepared.anchorData.property.2
  have anchorNonzero : prepared.anchorData.val ≠ 0 := by
    intro zero
    exact (lt_irrefl 0 (anchorPositive.trans_eq
      ((congrArg normSq zero).trans Gaussian.Norm.Basic.normSq_zero))).elim
  have mismatch : 1 - samples.geometric.sample stage * prepared.model.value.eval (input.sample stage) =
      (prepared.anchorData.val - samples.geometric.sample stage) * prepared.anchorData.val⁻¹ := by
    rw [prepared.model_value, Dense.Basic.DensePolynomial.eval_constant, prepared.inverseData.property]
    have cancel := Gaussian.Basic.Canonical.mul_inv_cancel prepared.anchorData.val anchorNonzero
    calc
      _ = prepared.anchorData.val * prepared.anchorData.val⁻¹ -
        samples.geometric.sample stage * prepared.anchorData.val⁻¹ := by rw [cancel]; rfl
      _ = _ := by ring1
  have inverseNorm : normSq (prepared.anchorData.val⁻¹) = (normSq prepared.anchorData.val)⁻¹ := by
    simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using
      Gaussian.Basic.Canonical.normSq_inv prepared.anchorData.val anchorNonzero
  rw [mismatch, Gaussian.Norm.Basic.normSq_mul, inverseNorm]
  have numerator := Arithmetic.mul_le_mul_of_nonneg_right_direct close (Field.inv_pos_direct anchorPositive).le
  have divided : tolerance / normSq prepared.anchorData.val ≤ tolerance / lower :=
    Field.div_le_div_of_nonneg_left_direct
      (Field.div_pos_direct (Arithmetic.mul_pos_direct lowerPositive allowancePositive) (by decide)).le
      lowerPositive prepared.anchorData.property.2
  have scalar : tolerance / lower = allowance / 4 := by
    apply Fraction.Field.mul_right_cancel_of_ne (c := lower) lowerPositive.ne'
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ lowerPositive.ne']
    change lower * allowance / 4 = (allowance / 4) * lower
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  exact numerator.trans (divided.trans_eq scalar)

/-- One further request pays root-residual noise against the same retained observation bound. -/
@[expose] def RefinementRequest (inverse : Canonical) (radicandLower allowance : Fraction.Rational)
    (start : Nat) : Type :=
  Search.Selection 1 start (min (radicandLower / 4)
    (allowance * radicandLower / (256 * (normSq inverse + 1))))

/-- Pay the original quarter schedule using actual saved alignment scalars, before later root readings are observed. -/
def prepareRefinementRequest (inverse : Canonical) (radicandLower allowance : Fraction.Rational)
    (positiveLower : 0 < radicandLower) (positiveAllowance : 0 < allowance) (start : Nat) :
    RefinementRequest inverse radicandLower allowance start :=
  Search.Selection.build 1 (by decide) start
    (min (radicandLower / 4) (allowance * radicandLower / (256 * (normSq inverse + 1))))
    (Basic.lt_min (Field.div_pos_direct positiveLower (by decide))
      (Field.div_pos_direct (Arithmetic.mul_pos_direct positiveAllowance positiveLower)
        (Arithmetic.mul_pos_direct (Fraction.Cast.Order.natCast_pos_direct (n := 256) (by decide))
          (Arithmetic.add_pos_of_nonneg_of_pos_direct (Gaussian.Norm.Basic.normSq_nonneg _) (by decide)))))

/-- Original power refinements agree uniformly with the reciprocals of the same actual saved root readings.

The same coordinate source supplies the initial branch comparison. The
actual polynomial observation supplies a uniform nonzero radicand bound,
and one finite request pays all subsequent root-residual noise. The input
need not be constant; the point and residual use its same original stage.
-/
theorem refine_reading_error
    (prepared : InversePreparation polynomial coordinates floor centerSamples
      lower ceiling allowance slope margin start)
    (lower_eq : lower = min 1 (site.denominatorValue / 16)) (lowerPositive : 0 < lower)
    (slope_eq : slope = Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial coordinates.box)
    (slopeNonnegative : 0 ≤ slope)
    (margin_eq : margin = neighborhood.sourceSeparation.margin) (marginPositive : 0 < margin)
    (constants : InverseRootComparison.Power.MismatchConstants degree)
    (allowance_eq : allowance = constants.allowance)
    (bound : Fraction.Rational) (bound_eq : bound = site.denominatorValue / 4)
    (request : RefinementRequest constants.inverse bound allowance prepared.request.stage)
    {input : GeometricApproximation} {inside : ∀ index, coordinates.box.Contains (input.sample index)}
    (samples : Progressive coordinates input inside) (stage : Nat) (later : request.stage ≤ stage)
    (pointInside : prepared.domain.Contains (input.sample stage)) (index : Nat) :
    normSq ((prepared.model.refinePower constants.inverse constants.inverse_eq index).value.eval
        (input.sample stage) - (samples.geometric.sample stage)⁻¹) ≤
      (quarterRadius (allowance / 4) index + 64 * normSq constants.inverse *
        (quarterRadius 1 stage / bound)) / normSq (samples.geometric.sample stage) := by
  let point := input.sample stage
  let root := samples.geometric.sample stage
  let rootError := quarterRadius 1 stage / bound
  have boundPositive : 0 < bound := bound_eq.symm ▸
    Field.div_pos_direct site.denominatorValue_positive (by decide)
  have allowancePositive : 0 < allowance := allowance_eq.symm ▸ constants.allowance_positive
  have residual := samples.sample_power_residual stage
  have radicandLower : bound ≤ normSq (polynomial.eval point) := bound_eq.trans_le
    (neighborhood.parameter_lower (coordinates.refines_original.contains (inside stage)))
  have radiusNonnegative : 0 ≤ quarterRadius 1 stage :=
    quarterRadius_nonneg (by decide) stage
  have errorNonnegative : 0 ≤ rootError := Field.div_nonneg_direct radiusNonnegative boundPositive.le
  have scaledResidual : normSq (root ^ degree.value - polynomial.eval point) ≤
      rootError * normSq (polynomial.eval point) := by
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct radicandLower errorNonnegative
    exact residual.trans ((Fraction.Field.div_mul_cancel_of_ne _ _ boundPositive.ne').symm.trans_le scaled)
  have stagePaid : quarterRadius 1 stage ≤ min (bound / 4)
      (allowance * bound / (256 * (normSq constants.inverse + 1))) := (request.later_accurate later).le
  have positiveFactor : 0 < normSq constants.inverse + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (Gaussian.Norm.Basic.normSq_nonneg _) (by decide)
  have positive256 : (0 : Fraction.Rational) < 256 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 256) (by decide)
  have noise : 64 * normSq constants.inverse * rootError ≤ allowance / 4 := by
    have cleared := (Field.le_div_iff_pos (Arithmetic.mul_pos_direct positive256 positiveFactor)).mp
      (stagePaid.trans (Basic.min_le_right _ _))
    have enlarge : normSq constants.inverse ≤ normSq constants.inverse + 1 :=
      (show normSq constants.inverse = normSq constants.inverse + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) (by decide))
    have enlarged := Arithmetic.mul_le_mul_of_nonneg_right_direct enlarge
      (Arithmetic.mul_nonneg_direct radiusNonnegative positive256.le)
    apply (Field.le_div_iff_pos (by decide : (0 : Fraction.Rational) < 4)).mpr
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := bound) ?_ boundPositive
    calc
      (64 * normSq constants.inverse * rootError) * 4 * bound =
          (rootError * bound) * (256 * normSq constants.inverse) := by ring1
      _ = quarterRadius 1 stage * (256 * normSq constants.inverse) :=
        congrArg (fun actual : Fraction.Rational => actual * (256 * normSq constants.inverse))
          (Fraction.Field.div_mul_cancel_of_ne _ _ boundPositive.ne')
      _ ≤ quarterRadius 1 stage * (256 * (normSq constants.inverse + 1)) :=
        (show quarterRadius 1 stage * (256 * normSq constants.inverse) =
          normSq constants.inverse * (quarterRadius 1 stage * 256) by ring1).trans_le
            (enlarged.trans_eq (by ring1))
      _ ≤ allowance * bound := cleared
  have seedLater : prepared.request.stage ≤ stage := request.lower.trans later
  have floorLater : floor.val ≤ stage :=
    ((Data.Nat.Order.le_max_left floor.val start).trans prepared.request.lower).trans seedLater
  have rootPositive : 0 < normSq root := lowerPositive.trans_le
    (lower_eq.trans_le (floor.sample_lower samples stage floorLater))
  have rootNonzero : root ≠ 0 := by
    intro zero
    exact (lt_irrefl 0 (rootPositive.trans_eq
      ((congrArg normSq zero).trans Gaussian.Norm.Basic.normSq_zero))).elim
  have initial := prepared.initial_mismatch lowerPositive allowancePositive slope_eq slopeNonnegative
    margin_eq marginPositive samples stage seedLater pointInside
  have combined : allowance / 4 + 64 * normSq constants.inverse * rootError ≤ allowance := by
    have halves : allowance / 4 + allowance / 4 ≤ allowance := by
      apply Arithmetic.le_of_mul_le_mul_right_direct (c := (4 : Fraction.Rational)) ?_ (by decide)
      have identity : (allowance / 4 + allowance / 4) * 4 = 2 * allowance := by
        calc
          _ = (allowance / 4) * 4 + (allowance / 4) * 4 := by ring1
          _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)]; ring1
      exact identity.trans_le ((Arithmetic.mul_le_mul_of_nonneg_right_direct
        (by decide : (2 : Fraction.Rational) ≤ 4) allowancePositive.le).trans_eq
          (Fraction.Field.mul_comm _ _))
    exact (Arithmetic.add_le_add_direct (Basic.le_refl _) noise).trans halves
  have allowanceUnit : allowance ≤ 1 :=
    allowance_eq.trans_le (constants.allowance_eq.trans_le (Basic.min_le_left _ _))
  have allowanceTaylor : allowance ≤ 1 / (8 * constants.coefficient) :=
    allowance_eq.trans_le (constants.allowance_eq.trans_le (Basic.min_le_right _ _))
  exact InverseRootComparison.Power.Model.refine_inverse_error prepared.model constants.inverse constants.inverse_eq
    constants.polynomial constants.polynomial_eq constants.coefficient constants.coefficient_eq
    point pointInside root rootNonzero errorNonnegative scaledResidual initial
    (combined.trans allowanceUnit) (combined.trans allowanceTaylor) index

end InversePreparation

end Purelib.Roots.Power.Track.Neighborhood.Coordinates.Progressive
