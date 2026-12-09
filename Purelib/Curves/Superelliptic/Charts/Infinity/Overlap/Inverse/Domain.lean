module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Inverse
import Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Transition
import Purelib.Data.Gaussian.Conjugate.Arithmetic
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Riemann.Readings.PreparedObservationNeighborhoods
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction
open Purelib.Geometry.Rational.Box.Square

/-!
# Positive ordinary domains of retained infinity inverse programs

A positive quarter-center quadrance floor protects the actual incoming
x samples from zero. Reciprocal variation computes a centered square
whose samples enter the retained inverse root's radicand region. Both
conditions are supplied automatically to the original inverse procedure.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Neighborhood.Inverse

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates (Progressive)
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate

variable {sheets : Nat} {curve : CoprimeCurve sheets} {sheet : Fin sheets}
  {point : Gaussian.Basic.Canonical}
  {pointInside : (curve.toCurve.infinityInverseCoordinates sheet).box.Contains point} {nonzero : point ≠ 0}
  {anchor : AtPoint curve.toCurve sheet point pointInside nonzero} {neighborhood : Neighborhood anchor}

/-- The original ordinary x observation belonging to the inverse's anchor parameter. -/
@[expose] def center (_inverse : Inverse neighborhood) : Gaussian.Basic.Canonical :=
  (point ^ curve.toCurve.infinityBasePower)⁻¹

/-- The retained inverse's original ordinary observation is nonzero. -/
theorem center_nonzero (inverse : Inverse neighborhood) : inverse.center ≠ 0 :=
  Gaussian.Field.inv_ne_zero_direct (Gaussian.Power.pow_ne_zero_direct point nonzero curve.toCurve.infinityBasePower)

/-- The reciprocal ordinary observation is exactly the same retained inverse-root radicand center. -/
theorem center_reciprocal (inverse : Inverse neighborhood) :
    inverse.center⁻¹ =
      (Power.Track.Neighborhood.exactRootObservation point nonzero curve.toCurve.rootDegree).center := by
  let radicand := point ^ curve.toCurve.infinityBasePower
  have radicandNonzero : radicand ≠ 0 := Gaussian.Power.pow_ne_zero_direct point nonzero _
  have reciprocalNonzero : radicand⁻¹ ≠ 0 := Gaussian.Field.inv_ne_zero_direct radicandNonzero
  have double : (radicand⁻¹)⁻¹ = radicand := Gaussian.Field.mul_right_cancel_of_ne reciprocalNonzero
    ((Gaussian.Basic.Canonical.inv_mul_cancel _ reciprocalNonzero).trans
      (Gaussian.Basic.Canonical.mul_inv_cancel _ radicandNonzero).symm)
  exact double.trans (congrArg (fun exponent => point ^ exponent) curve.infinityBasePower_eq)

/-- A positive x square whose actual samples pay the same retained inverse-root radicand domain.

The radius retains both quarter-center quadrance clearance and reciprocal
containment. Every contained rational sample supplies these two scalar
certificates for that same original observation and inverse coordinate bank.
-/
@[expose] def Domain (inverse : Inverse neighborhood) : Type :=
  (radius : Fraction.Rational) × PSigma fun (positive : 0 < radius) =>
    ∀ value : Gaussian.Basic.Canonical,
      (Centered.BoxTransport.centeredBox inverse.center radius positive.le).Contains value →
      Gaussian.Norm.Basic.normSq inverse.center / 4 ≤ Gaussian.Norm.Basic.normSq value ∧
        inverse.coordinates.box.Contains value⁻¹ ∧ neighborhood.ordinary.box.Contains value

namespace Domain

variable {inverse : Inverse neighborhood}

/-- The actual half-width of the retained ordinary inverse domain. -/
@[expose] def radius (domain : Domain inverse) : Fraction.Rational := domain.1

/-- The retained ordinary inverse domain has strictly positive half-width. -/
theorem radius_positive (domain : Domain inverse) : 0 < domain.radius := domain.2.1

/-- The original ordinary parameter square on which the inverse's scalar conditions are automatic. -/
@[expose] def box (domain : Domain inverse) : Box :=
  Centered.BoxTransport.centeredBox inverse.center domain.radius domain.radius_positive.le

/-- The same original ordinary observation lies in its retained inverse domain. -/
theorem center_inside (domain : Domain inverse) : domain.box.Contains inverse.center :=
  centeredBox_center inverse.center domain.radius_positive.le

/-- Every contained incoming x sample keeps the original positive quarter-center quadrance floor. -/
theorem lower (domain : Domain inverse) {value : Gaussian.Basic.Canonical} (inside : domain.box.Contains value) :
    Gaussian.Norm.Basic.normSq inverse.center / 4 ≤ Gaussian.Norm.Basic.normSq value :=
  (domain.2.2 value inside).1

/-- Every actual reciprocal of a contained incoming x sample enters the same retained inverse-root coordinate region. -/
theorem reciprocal_inside (domain : Domain inverse) {value : Gaussian.Basic.Canonical}
    (inside : domain.box.Contains value) : inverse.coordinates.box.Contains value⁻¹ :=
  (domain.2.2 value inside).2.1

/-- Every contained incoming x sample belongs to the same retained original ordinary inverse bank. -/
theorem ordinary_inside (domain : Domain inverse) {value : Gaussian.Basic.Canonical}
    (inside : domain.box.Contains value) : neighborhood.ordinary.box.Contains value :=
  (domain.2.2 value inside).2.2

/-- Compute a positive ordinary inverse domain from the retained root coordinate radius and reciprocal variation.

The original ordinary observation supplies finite nonzero and ambient
bounds. One minimum pays its positive observation radius and the same
inverse root's radicand radius. No root isolation or inverse preparation
is repeated while choosing this domain or producing its scalar certificates.
-/
def ofInverse (inverse : Inverse neighborhood) : Domain inverse := by
  let site := ObservationNeighborhood.ofPoint coordinatePolynomial 0 inverse.center (by
    rw [coordinatePolynomial_eval]
    exact inverse.center_nonzero)
  have centerSame : site.center = inverse.center := rfl
  let lower := Gaussian.Norm.Basic.normSq inverse.center / 4
  have lowerPositive : 0 < lower := Fraction.Order.Field.div_pos_direct
    (Gaussian.Norm.Basic.normSq_pos inverse.center_nonzero) (by decide)
  let slope := Gaussian.Power.Bounds.inverseSlope site.ambient.normSqBound lower 1
  have slopeNonnegative : 0 ≤ slope :=
    Gaussian.Power.Bounds.inverseSlope_nonnegative site.ambient.normSqBound_nonneg lowerPositive 1
  let movementRadius := variationRadius (4 * inverse.coordinates.radius ^ 2) slope
  have movementPositive : 0 < movementRadius := variationRadius_positive
    (Order.Arithmetic.mul_pos_direct (by decide)
      (Order.Arithmetic.pow_pos_direct inverse.coordinates.radius_positive 2)) slopeNonnegative
  let radius := min site.radius (min movementRadius neighborhood.ordinary.radius)
  have radiusPositive : 0 < radius := Fraction.Order.Basic.lt_min site.radius_positive
    (Fraction.Order.Basic.lt_min movementPositive neighborhood.ordinary.radius_positive)
  have radiusObservation : radius ≤ site.radius := Fraction.Order.Basic.min_le_left _ _
  have radiusMovement : radius ≤ movementRadius :=
    (Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_left _ _)
  have radiusOrdinary : radius ≤ neighborhood.ordinary.radius :=
    (Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_right _ _)
  let region := Centered.BoxTransport.centeredBox inverse.center radius radiusPositive.le
  have centerInside : region.Contains inverse.center := centeredBox_center _ radiusPositive.le
  have refines : region.Refines site.ambient := site.box_refines radiusPositive.le radiusObservation
  have sampleLower {value : Gaussian.Basic.Canonical} (inside : region.Contains value) :
      lower ≤ Gaussian.Norm.Basic.normSq value := by
    have bound := site.denominator_lower radiusPositive.le radiusObservation inside
    rw [site.denominatorValue_eq, coordinatePolynomial_eval, coordinatePolynomial_eval, centerSame] at bound
    simpa only [lower, Gaussian.Norm.Basic.normSq_eq_canonical] using bound
  have budget : slope * (8 * radius ^ 2) ≤ inverse.coordinates.radius ^ 2 := by
    have paid := variation_error_le_quarter slopeNonnegative radiusPositive.le radiusMovement
    have scalar : 4 * inverse.coordinates.radius ^ 2 / 4 = inverse.coordinates.radius ^ 2 := by
      rw [Fraction.Field.div_eq_mul_inv_direct]
      have cancel : (4 : Fraction.Rational) * (4 : Fraction.Rational)⁻¹ = 1 := by decide
      calc
        _ = inverse.coordinates.radius ^ 2 * (4 * (4 : Fraction.Rational)⁻¹) := by ring1
        _ = _ := by rw [cancel, Fraction.Field.mul_one_direct]
    exact paid.trans_eq scalar
  refine ⟨radius, radiusPositive, ?_⟩
  intro value inside
  refine ⟨sampleLower inside, ?_, ?_⟩
  · have distance := Box.normSq_sub_le_diagonalSq inside centerInside
    rw [Centered.BoxTransport.centeredBox_diagonalSq] at distance
    have reciprocals := Gaussian.Power.Bounds.normSq_inv_sub_inv_le site.ambient.normSqBound_nonneg lowerPositive 1
      (site.ambient.normSq_le_normSqBound (refines.contains inside))
      (site.ambient.normSq_le_normSqBound (refines.contains centerInside))
      (sampleLower inside) (sampleLower centerInside)
    rw [pow_one, pow_one, inverse.center_reciprocal] at reciprocals
    exact Box.Square.Centered.centeredBox_contains_of_normSq_sub_le inverse.coordinates.radius_positive.le
      (reciprocals.trans ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        distance slopeNonnegative).trans budget))
  · exact (centeredBox_refines inverse.center radiusPositive.le
      neighborhood.ordinary.radius_positive.le radiusOrdinary).contains inside

/-- Construct incoming x apartness from the domain's original positive sample quadrance floor. -/
@[expose] def possibleApart (domain : Domain inverse) (input : GeometricApproximation)
    (inside : ∀ index, domain.box.Contains (input.sample index)) :
    Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process :=
  input.possibleApart (Gaussian.Norm.Basic.normSq inverse.center / 4)
    (Fraction.Order.Field.div_pos_direct (Gaussian.Norm.Basic.normSq_pos inverse.center_nonzero) (by decide))
    (fun index => domain.lower (inside index))

/-- Every reciprocal input sample in the ordinary domain enters the same retained inverse coordinate bank. -/
theorem input_inside (domain : Domain inverse) (input : GeometricApproximation)
    (inside : ∀ index, domain.box.Contains (input.sample index)) (index : Nat) :
    inverse.coordinates.box.Contains ((input.reciprocal (domain.possibleApart input inside)).sample index) := by
  rw [input.reciprocal_sample_inv]
  exact domain.reciprocal_inside (inside index)

/-- Both original chart cache families over the same actual incoming ordinary x stream.

The retained inverse parameter and infinity unit caches form the first
component. The second component consumes the incoming x stream directly
using the same original ordinary bank retained by the overlap region.
-/
@[expose] def Prepared (domain : Domain inverse) (input : GeometricApproximation)
    (inside : ∀ index, domain.box.Contains (input.sample index)) : Type 1 :=
  Result inverse input (domain.possibleApart input inside) (domain.input_inside input inside) ×
    neighborhood.ordinary.Progressive input (fun index => domain.ordinary_inside (inside index))

namespace Prepared

variable {domain : Domain inverse} {input : GeometricApproximation}
  {inside : ∀ index, domain.box.Contains (input.sample index)}

/-- The actual inverse parameter and its same original infinity/ordinary overlap caches. -/
@[expose] def infinity (prepared : Prepared domain input inside) :
    Result inverse input (domain.possibleApart input inside) (domain.input_inside input inside) := prepared.1

/-- The original ordinary inverse caches consuming the actual incoming x stream. -/
@[expose] def ordinary (prepared : Prepared domain input inside) :
    neighborhood.ordinary.Progressive input (fun index => domain.ordinary_inside (inside index)) := prepared.2

/-- The actual infinity parameter emitted by the retained inverse-root caches. -/
@[expose] def parameter (prepared : Prepared domain input inside) : GeometricApproximation :=
  prepared.infinity.parameter

/-- The original chart caches attached to the same emitted infinity parameter. -/
@[expose] def charts (prepared : Prepared domain input inside) :
    Neighborhood.Prepared anchor prepared.parameter
      (fun index => neighborhood.refines_source.contains (prepared.infinity.parameter_inside index)) :=
  prepared.infinity.charts

/-- Forward affine x reconstruction agrees with the actual incoming ordinary x program. -/
def base_equivalent (prepared : Prepared domain input inside) :
    NamedEquivalent (Infinity.progressiveBase curve.toCurve prepared.parameter prepared.charts.apart).name
      (CoherentNamed.ofApproximation input.toApproximation).name := prepared.infinity.base_equivalent

/-- The actual infinity y reconstruction agrees with the ordinary cache on the same requested x stream.

The original overlap compares the reconstructed y stream with its original
ordinary cache on retained x samples. Forward x agreement transports their
polynomial values to the incoming x stream. Both caches retain the same
original ordinary bank, so its inverse comparison proves y agreement.
-/
def value_equivalent (prepared : Prepared domain input inside) :
    NamedEquivalent
      (Infinity.progressiveValue curve.toCurve sheet prepared.parameter
        (fun index => neighborhood.refines_source.contains (prepared.infinity.parameter_inside index))
        prepared.charts.coordinate prepared.charts.apart).name prepared.ordinary.value.name := by
  let joined := prepared.infinity.charts.overlap
  let original := prepared.ordinary
  let transported := original.castCoordinates neighborhood.ordinary_eq
  have bases := joined.base_equivalent.symm.trans prepared.base_equivalent
  have polynomialValues := Horner.horner_respects
    (CoherentNamed.ofApproximation joined.baseSamples.toApproximation)
    (CoherentNamed.ofApproximation input.toApproximation)
    (CoherentNamed.Coherence.exact 0) (CoherentNamed.Coherence.exact 0)
    bases (NamedEquivalent.refl _) curve.polynomial.coeffs
  have caches := Progressive.equivalent_of_parameter_values joined.ordinaryCoordinate transported polynomialValues
  have comparison := joined.equivalent.trans caches
  have same := original.castCoordinates_value neighborhood.ordinary_eq
  exact Eq.mp (congrArg (fun reading => NamedEquivalent
    (Infinity.progressiveValue curve.toCurve sheet prepared.parameter
      (fun index => neighborhood.refines_source.contains (prepared.infinity.parameter_inside index))
      prepared.charts.coordinate prepared.charts.apart).name reading.name) same) comparison

/-- An original parameter is recovered through its same ordinary x program and the retained inverse request. -/
def parameter_equivalent (prepared : Prepared domain input inside) (original : GeometricApproximation)
    (originalInside : ∀ index, neighborhood.box.Contains (original.sample index))
    (originalCharts : Neighborhood.Prepared anchor original
      (fun index => neighborhood.refines_source.contains (originalInside index)))
    (base : NamedEquivalent (Infinity.progressiveBase curve.toCurve original originalCharts.apart).name
      (CoherentNamed.ofApproximation input.toApproximation).name) :
    Equivalent original.toApproximation prepared.parameter.toApproximation :=
  prepared.infinity.parameter_equivalent original originalInside originalCharts base

end Prepared

/-- Construct both chart cache families over an incoming x stream in the computed positive ordinary domain. -/
@[expose] def prepare (domain : Domain inverse) (input : GeometricApproximation)
    (inside : ∀ index, domain.box.Contains (input.sample index)) :
    Prepared domain input inside :=
  ⟨inverse.prepare input (domain.possibleApart input inside) (domain.input_inside input inside),
    Progressive.ofInput neighborhood.ordinary input (fun index => domain.ordinary_inside (inside index))⟩

end Domain

/-- Retain the original inverse root bank together with its computed positive ordinary domain.

Both components share the same inverse coordinate bank. Passing this
retained pair to later requests reuses the selected track and preparations
instead of evaluating their construction again through a type index.
-/
def withDomain (neighborhood : Neighborhood anchor) : (inverse : Inverse neighborhood) × Domain inverse :=
  let inverse := ofNeighborhood (curve := curve) neighborhood
  ⟨inverse, Domain.ofInverse inverse⟩

end Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Neighborhood.Inverse

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Neighborhood.AtCoordinates.Inverse

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
open Purelib.Riemann.RootContinuation
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods

variable {sheets : Nat} {curve : Curve sheets} {count : Nat}
  {site : ObservationNeighborhood (curve.infinityPolynomial curve.infinityBasePower) count}
  {ambient : Box}
  {track : Power.Track ((curve.infinityPolynomial curve.infinityBasePower).eval site.center) curve.rootDegree ambient}
  {sourceNeighborhood : Power.Track.Neighborhood (curve.infinityPolynomial curve.infinityBasePower)
    curve.rootDegree site track}
  {coordinates : Power.Track.Neighborhood.Coordinates sourceNeighborhood}
  {point : Gaussian.Basic.Canonical} {pointInside : coordinates.box.Contains point} {nonzero : point ≠ 0}
  {anchor : AtPoint.PreparedCoordinates curve coordinates point pointInside nonzero}

variable {region : AtCoordinates curve coordinates anchor}

/-- The selected reciprocal-input square's positive radius, read from its actual retained branch. -/
@[expose] def radicandRadius (inverse : Inverse region) : Rat.Fraction.Rational :=
  match inverse with
  | .inl _ => region.radius
  | .inr root => root.coordinates.radius

/-- The selected reciprocal-input radius is strictly positive on both original branches. -/
theorem radicandRadius_positive (inverse : Inverse region) : 0 < inverse.radicandRadius := by
  cases inverse with
  | inl same => exact region.radius_positive
  | inr root => exact root.coordinates.radius_positive

/-- The reciprocal of the actual affine x center is its original primitive-power radicand. -/
theorem center_reciprocal (inverse : Inverse region) : inverse.center⁻¹ = point ^ curve.infinityBasePower :=
  Gaussian.Basic.Canonical.inv_inv_nonzero _ (Gaussian.Power.pow_ne_zero_direct point nonzero _)

/-- A paid quadrance displacement belongs to the same actual selected reciprocal-input square. -/
theorem radicand_contains (inverse : Inverse region) {value : Gaussian.Basic.Canonical}
    (bounded : Gaussian.Norm.Basic.normSq (value - point ^ curve.infinityBasePower) ≤
      inverse.radicandRadius ^ 2) : inverse.radicandBox.Contains value := by
  cases inverse with
  | inl same =>
    change Gaussian.Norm.Basic.normSq (value - point ^ curve.infinityBasePower) ≤ region.radius ^ 2 at bounded
    rw [same.down, pow_one] at bounded
    exact Box.Square.Centered.centeredBox_contains_of_normSq_sub_le region.radius_positive.le bounded
  | inr root =>
    exact Box.Square.Centered.centeredBox_contains_of_normSq_sub_le root.coordinates.radius_positive.le bounded

/-- A retained ordinary x region and the automatic inverse/component/ordinary-cache procedure on that region.

Both inverse branches share the same quarter-center lower floor and
reciprocal containment. The incoming callback captures the actual ordinary
parent values once before requests, and retains both original cache families.
-/
@[expose] def Domain (inverse : Inverse region) : Type 1 :=
  (regionData : {radius : Rat.Fraction.Rational // 0 < radius ∧
    ∀ (positive : 0 < radius) (value : Gaussian.Basic.Canonical),
      (Centered.BoxTransport.centeredBox inverse.center radius positive.le).Contains value →
      Gaussian.Norm.Basic.normSq inverse.center / 4 ≤ Gaussian.Norm.Basic.normSq value ∧
        inverse.radicandBox.Contains value⁻¹ ∧ anchor.2.ordinary.val.box.Contains value}) ×
  ((input : GeometricApproximation) →
    (inside : ∀ index,
      (Centered.BoxTransport.centeredBox inverse.center regionData.val regionData.property.1.le).Contains
        (input.sample index)) →
    let apart := input.possibleApart (Gaussian.Norm.Basic.normSq inverse.center / 4)
      (Rat.Fraction.Order.Field.div_pos_direct
        (Gaussian.Norm.Basic.normSq_pos inverse.center_nonzero) (by decide))
      (fun index => (regionData.property.2 regionData.property.1 _ (inside index)).1)
    (infinity : inverse.Input input apart (fun index =>
      Eq.mpr (congrArg (fun value : Gaussian.Basic.Canonical => inverse.radicandBox.Contains value)
        (input.reciprocal_sample_inv apart index))
        (regionData.property.2 regionData.property.1 _ (inside index)).2.1)) ×
      (ordinary : anchor.2.ordinary.val.Progressive input
        (fun index => (regionData.property.2 regionData.property.1 _ (inside index)).2.2)) ×
        NamedEquivalent (Infinity.progressiveBase curve infinity.parameter infinity.charts.apart).name
          (CoherentNamed.ofApproximation input.toApproximation).name ×
        NamedEquivalent
          (Infinity.valueOfParameter curve (infinity.parameter.prepared infinity.charts.apart)
            (infinity.parameter.preparedApart infinity.charts.apart) infinity.charts.output.value).name
          ordinary.value.name)

namespace Domain

variable {inverse : Inverse region}

/-- The actual retained ordinary x half-width. -/
@[expose] def radius (domain : Domain inverse) : Rat.Fraction.Rational :=
  domain.1.val

/-- The actual ordinary x half-width is positive. -/
theorem radius_positive (domain : Domain inverse) : 0 < domain.radius :=
  domain.1.property.1

/-- Every sample in the positive ordinary x square satisfies the floor, reciprocal and ordinary bounds. -/
theorem conditions (domain : Domain inverse) (value : Gaussian.Basic.Canonical)
    (inside : (Centered.BoxTransport.centeredBox inverse.center domain.1.val domain.1.property.1.le).Contains value) :
    Gaussian.Norm.Basic.normSq inverse.center / 4 ≤ Gaussian.Norm.Basic.normSq value ∧
      inverse.radicandBox.Contains value⁻¹ ∧ anchor.2.ordinary.val.box.Contains value :=
  domain.1.property.2 domain.1.property.1 value inside

/-- The automatic incoming procedure captured once by the same original domain preparation. -/
@[expose] def prepareAt (domain : Domain inverse) (input : GeometricApproximation)
    (inside : ∀ index,
      (Centered.BoxTransport.centeredBox inverse.center domain.1.val domain.1.property.1.le).Contains
        (input.sample index)) :
    let apart := input.possibleApart (Gaussian.Norm.Basic.normSq inverse.center / 4)
      (Rat.Fraction.Order.Field.div_pos_direct
        (Gaussian.Norm.Basic.normSq_pos inverse.center_nonzero) (by decide))
      (fun index => (domain.1.property.2 domain.1.property.1 _ (inside index)).1)
    (infinity : inverse.Input input apart (fun index =>
      Eq.mpr (congrArg (fun value : Gaussian.Basic.Canonical => inverse.radicandBox.Contains value)
        (input.reciprocal_sample_inv apart index))
        (domain.1.property.2 domain.1.property.1 _ (inside index)).2.1)) ×
      (ordinary : anchor.2.ordinary.val.Progressive input
        (fun index => (domain.1.property.2 domain.1.property.1 _ (inside index)).2.2)) ×
        NamedEquivalent (Infinity.progressiveBase curve infinity.parameter infinity.charts.apart).name
          (CoherentNamed.ofApproximation input.toApproximation).name ×
        NamedEquivalent
          (Infinity.valueOfParameter curve (infinity.parameter.prepared infinity.charts.apart)
            (infinity.parameter.preparedApart infinity.charts.apart) infinity.charts.output.value).name
          ordinary.value.name :=
  domain.2 input inside

/-- The same saved positive ordinary x square. -/
@[expose] def box (domain : Domain inverse) : Box :=
  Centered.BoxTransport.centeredBox inverse.center domain.radius domain.radius_positive.le

/-- The actual ordinary x center belongs to the saved positive domain. -/
theorem center_inside (domain : Domain inverse) : domain.box.Contains inverse.center :=
  centeredBox_center inverse.center domain.radius_positive.le

/-- Each contained x sample keeps the same original quarter-center quadrance floor. -/
theorem lower (domain : Domain inverse) {value : Gaussian.Basic.Canonical} (inside : domain.box.Contains value) :
    Gaussian.Norm.Basic.normSq inverse.center / 4 ≤ Gaussian.Norm.Basic.normSq value :=
  (domain.conditions value inside).1

/-- Each actual reciprocal x sample enters the same retained inverse-input box. -/
theorem reciprocal_inside (domain : Domain inverse) {value : Gaussian.Basic.Canonical}
    (inside : domain.box.Contains value) : inverse.radicandBox.Contains value⁻¹ :=
  (domain.conditions value inside).2.1

/-- Each contained x sample belongs to the same original ordinary bank selected by the anchor. -/
theorem ordinary_inside (domain : Domain inverse) {value : Gaussian.Basic.Canonical}
    (inside : domain.box.Contains value) : anchor.2.ordinary.val.box.Contains value :=
  (domain.conditions value inside).2.2

/-- Construct incoming x apartness from the retained domain's same positive quadrance floor. -/
@[expose] def possibleApart (domain : Domain inverse) (input : GeometricApproximation)
    (inside : ∀ index, domain.box.Contains (input.sample index)) :
    Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process :=
  input.possibleApart (Gaussian.Norm.Basic.normSq inverse.center / 4)
    (Rat.Fraction.Order.Field.div_pos_direct (Gaussian.Norm.Basic.normSq_pos inverse.center_nonzero) (by decide))
    (fun index => domain.lower (inside index))

/-- Every reciprocal of a contained actual input sample belongs to the same inverse-input region. -/
theorem input_inside (domain : Domain inverse) (input : GeometricApproximation)
    (inside : ∀ index, domain.box.Contains (input.sample index)) (index : Nat) :
    inverse.radicandBox.Contains ((input.reciprocal (domain.possibleApart input inside)).sample index) := by
  rw [input.reciprocal_sample_inv]
  exact domain.reciprocal_inside (inside index)

/-- The same retained inverse input/output caches and an ordinary output reading the original incoming x stream. -/
@[expose] def Prepared (domain : Domain inverse) (input : GeometricApproximation)
    (inside : ∀ index, domain.box.Contains (input.sample index)) : Type 1 :=
  (infinity : inverse.Input input (domain.possibleApart input inside) (domain.input_inside input inside)) ×
  (ordinary : anchor.2.ordinary.val.Progressive input (fun index => domain.ordinary_inside (inside index))) ×
  (NamedEquivalent (Infinity.progressiveBase curve infinity.parameter infinity.charts.apart).name
    (CoherentNamed.ofApproximation input.toApproximation).name ×
  NamedEquivalent
    (Infinity.valueOfParameter curve (infinity.parameter.prepared infinity.charts.apart)
      (infinity.parameter.preparedApart infinity.charts.apart) infinity.charts.output.value).name
    ordinary.value.name)

/-- Read the automatic incoming procedure captured once by the same original domain preparation. -/
@[expose] def prepare (domain : Domain inverse) (input : GeometricApproximation)
    (inside : ∀ index, domain.box.Contains (input.sample index)) : domain.Prepared input inside :=
  domain.2 input inside

/-- Compute a positive ordinary inverse domain from the retained root coordinate radius and reciprocal variation.

The original ordinary observation supplies finite nonzero and ambient
bounds. One minimum pays its positive observation radius and the same
inverse root's radicand radius. One actual ordinary parent is bound before
the incoming callback; root selection and region preparation are retained.
-/
def ofInverse (inverse : Inverse region) : Domain inverse := by
  let site := ObservationNeighborhood.ofPoint coordinatePolynomial 0 inverse.center (by
    rw [coordinatePolynomial_eval]
    exact inverse.center_nonzero)
  have centerSame : site.center = inverse.center := rfl
  let lower := Gaussian.Norm.Basic.normSq inverse.center / 4
  have lowerPositive : 0 < lower := Fraction.Order.Field.div_pos_direct
    (Gaussian.Norm.Basic.normSq_pos inverse.center_nonzero) (by decide)
  let slope := Gaussian.Power.Bounds.inverseSlope site.ambient.normSqBound lower 1
  have slopeNonnegative : 0 ≤ slope :=
    Gaussian.Power.Bounds.inverseSlope_nonnegative site.ambient.normSqBound_nonneg lowerPositive 1
  let movementRadius := variationRadius (4 * inverse.radicandRadius ^ 2) slope
  have movementPositive : 0 < movementRadius := variationRadius_positive
    (Order.Arithmetic.mul_pos_direct (by decide)
      (Order.Arithmetic.pow_pos_direct inverse.radicandRadius_positive 2)) slopeNonnegative
  let radius := min site.radius (min movementRadius anchor.2.ordinary.val.radius)
  have radiusPositive : 0 < radius := Fraction.Order.Basic.lt_min site.radius_positive
    (Fraction.Order.Basic.lt_min movementPositive anchor.2.ordinary.val.radius_positive)
  have radiusObservation : radius ≤ site.radius := Fraction.Order.Basic.min_le_left _ _
  have radiusMovement : radius ≤ movementRadius :=
    (Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_left _ _)
  have radiusOrdinary : radius ≤ anchor.2.ordinary.val.radius :=
    (Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_right _ _)
  let region := Centered.BoxTransport.centeredBox inverse.center radius radiusPositive.le
  have centerInside : region.Contains inverse.center := centeredBox_center _ radiusPositive.le
  have refines : region.Refines site.ambient := site.box_refines radiusPositive.le radiusObservation
  have sampleLower {value : Gaussian.Basic.Canonical} (inside : region.Contains value) :
      lower ≤ Gaussian.Norm.Basic.normSq value := by
    have bound := site.denominator_lower radiusPositive.le radiusObservation inside
    rw [site.denominatorValue_eq, coordinatePolynomial_eval, coordinatePolynomial_eval, centerSame] at bound
    simpa only [lower, Gaussian.Norm.Basic.normSq_eq_canonical] using bound
  have budget : slope * (8 * radius ^ 2) ≤ inverse.radicandRadius ^ 2 := by
    have paid := variation_error_le_quarter slopeNonnegative radiusPositive.le radiusMovement
    have scalar : 4 * inverse.radicandRadius ^ 2 / 4 = inverse.radicandRadius ^ 2 := by
      rw [Fraction.Field.div_eq_mul_inv_direct]
      have cancel : (4 : Fraction.Rational) * (4 : Fraction.Rational)⁻¹ = 1 := by decide
      calc
        _ = inverse.radicandRadius ^ 2 * (4 * (4 : Fraction.Rational)⁻¹) := by ring1
        _ = _ := by rw [cancel, Fraction.Field.mul_one_direct]
    exact paid.trans_eq scalar
  have conditions : ∀ value : Gaussian.Basic.Canonical,
      (Centered.BoxTransport.centeredBox inverse.center radius radiusPositive.le).Contains value →
      Gaussian.Norm.Basic.normSq inverse.center / 4 ≤ Gaussian.Norm.Basic.normSq value ∧
        inverse.radicandBox.Contains value⁻¹ ∧ anchor.2.ordinary.val.box.Contains value := by
    intro value inside
    refine ⟨sampleLower inside, ?_, ?_⟩
    · have distance := Box.normSq_sub_le_diagonalSq inside centerInside
      rw [Centered.BoxTransport.centeredBox_diagonalSq] at distance
      have reciprocals := Gaussian.Power.Bounds.normSq_inv_sub_inv_le site.ambient.normSqBound_nonneg lowerPositive 1
        (site.ambient.normSq_le_normSqBound (refines.contains inside))
        (site.ambient.normSq_le_normSqBound (refines.contains centerInside))
        (sampleLower inside) (sampleLower centerInside)
      rw [pow_one, pow_one, inverse.center_reciprocal] at reciprocals
      exact inverse.radicand_contains
        (reciprocals.trans ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
          distance slopeNonnegative).trans budget))
    · exact (centeredBox_refines inverse.center radiusPositive.le
        anchor.2.ordinary.val.radius_positive.le radiusOrdinary).contains inside

  let center := inverse.center
  have fibreNonzero : curve.polynomial.eval center ≠ 0 :=
    Infinity.affine_parameter_nonzero_of_unit curve point nonzero (coordinates.parameter_nonzero pointInside)
  let label := anchor.2.label
  let ordinarySite := ObservationNeighborhood.ofPoint curve.polynomial 0 center fibreNonzero
  let ordinaryParent := curve.sheetNeighborhoods center fibreNonzero label
  let ordinary := anchor.2.ordinary.val
  refine ⟨⟨radius, radiusPositive, fun _ => conditions⟩, ?_⟩
  intro input inside
  let apart := input.possibleApart (Gaussian.Norm.Basic.normSq inverse.center / 4) lowerPositive
    (fun index => (conditions _ (inside index)).1)
  have reciprocalInside : ∀ index, inverse.radicandBox.Contains ((input.reciprocal apart).sample index) := by
    intro index
    rw [input.reciprocal_sample_inv]
    exact (conditions _ (inside index)).2.1
  let result := inverse.prepareInput input apart reciprocalInside
  let ordinaryOutput := Power.Track.Neighborhood.Coordinates.Progressive.ofInput
    (polynomial := curve.polynomial) (degree := curve.rootDegree) (site := ordinarySite)
    (ambient := ordinaryParent.1) (track := ordinaryParent.2.1) (neighborhood := ordinaryParent.2.2)
    ordinary input (fun index => (conditions _ (inside index)).2.2)
  let baseComparison := result.base_equivalent
  let joined := result.charts
  have bases := joined.base_equivalent.symm.trans baseComparison
  have polynomialValues := Horner.horner_respects
    (CoherentNamed.ofApproximation (joined.baseSamples.tail joined.overlap.1).toApproximation)
    (CoherentNamed.ofApproximation input.toApproximation)
    (CoherentNamed.Coherence.exact 0) (CoherentNamed.Coherence.exact 0)
    bases (NamedEquivalent.refl _) curve.polynomial.coeffs
  have caches := Power.Track.Neighborhood.Coordinates.Progressive.equivalent_of_parameter_values
    (polynomial := curve.polynomial) (degree := curve.rootDegree) (site := ordinarySite)
    (ambient := ordinaryParent.1) (track := ordinaryParent.2.1) (neighborhood := ordinaryParent.2.2)
    joined.overlap.2.2.val ordinaryOutput polynomialValues
  have baseSame := (Infinity.progressiveBase_equivalent curve result.parameter joined.apart).transport rfl
    (congrArg (fun stream : GeometricApproximation => stream.toApproximation.toNamed) joined.baseSamples_eq).symm
  have valueSame := (Infinity.valueSamples_equivalent curve result.parameter joined.apart
    joined.output.geometric).transport rfl
      (congrArg (fun stream : GeometricApproximation => stream.toApproximation.toNamed) joined.valueSamples_eq).symm
  have overlapComparison := Overlap.Samples.equivalent_of_values_with
    joined.baseSamples joined.valueSamples joined.overlap
    (Infinity.progressiveBase curve result.parameter joined.apart)
    (Infinity.valueOfParameter curve (result.parameter.prepared joined.apart)
      (result.parameter.preparedApart joined.apart) joined.output.value)
    baseSame valueSame (Infinity.equation_of_unit_samples curve result.parameter joined.apart
      joined.output.geometric (fun index => joined.output.sample_power_residual index))
    (fun tailEquation actualValue => ⟨actualValue,
      Power.Track.Neighborhood.Coordinates.Progressive.equivalent_of_power_equation
      (polynomial := curve.polynomial) (degree := curve.rootDegree) (site := ordinarySite)
      (ambient := ordinaryParent.1) (track := ordinaryParent.2.1) (neighborhood := ordinaryParent.2.2)
      joined.overlap.2.2.val (joined.valueSamples.tail joined.overlap.1) joined.overlap.2.2.property tailEquation⟩)
  let valueComparison := overlapComparison.trans caches
  exact ⟨result, ordinaryOutput, baseComparison, valueComparison⟩

namespace Prepared

variable {domain : Domain inverse} {input : GeometricApproximation}
  {inside : ∀ index, domain.box.Contains (input.sample index)}

/-- Retained inverse branch, reciprocal, parameter, and component overlap outputs. -/
@[expose] def infinity (prepared : domain.Prepared input inside) :
    inverse.Input input (domain.possibleApart input inside) (domain.input_inside input inside) :=
  prepared.1

/-- Original ordinary output consuming the actual incoming x stream. -/
@[expose] def ordinary (prepared : domain.Prepared input inside) :
    anchor.2.ordinary.val.Progressive input (fun index => domain.ordinary_inside (inside index)) :=
  prepared.2.1

/-- Forward affine x reconstruction agreement with the incoming ordinary program. -/
@[expose] def base_equivalent (prepared : domain.Prepared input inside) :
    NamedEquivalent (Infinity.progressiveBase curve prepared.1.parameter prepared.1.charts.apart).name
      (CoherentNamed.ofApproximation input.toApproximation).name :=
  prepared.2.2.1

/-- Component y agreement with the original ordinary output on the same input x stream. -/
@[expose] def value_equivalent (prepared : domain.Prepared input inside) :
    NamedEquivalent
      (Infinity.valueOfParameter curve (prepared.1.parameter.prepared prepared.1.charts.apart)
        (prepared.1.parameter.preparedApart prepared.1.charts.apart) prepared.1.charts.output.value).name
      prepared.2.1.value.name :=
  prepared.2.2.2

/-- Read the actual parameter stream retained by the same inverse input preparation. -/
@[expose] def parameter (prepared : domain.Prepared input inside) : GeometricApproximation :=
  prepared.1.parameter

/-- Read the actual component unit/output and affine overlap caches on the same retained parameter stream. -/
@[expose] def charts (prepared : domain.Prepared input inside) := prepared.1.charts

/-- The same actual ordinary input recovers an original parameter through the retained component bank. -/
def parameter_equivalent (prepared : domain.Prepared input inside) (original : GeometricApproximation)
    (originalInside : ∀ index, region.box.Contains (original.sample index))
    (originalCharts : PreparedCoordinates curve coordinates anchor original
      (fun index => region.refines_source.contains (originalInside index)))
    (base : NamedEquivalent (Infinity.progressiveBase curve original originalCharts.apart).name
      (CoherentNamed.ofApproximation input.toApproximation).name) :
    Equivalent original.toApproximation prepared.parameter.toApproximation :=
  prepared.1.parameter_equivalent original originalInside originalCharts base

end Prepared

end Domain

/-- Prepare one automatic primitive inverse branch and its positive ordinary domain once. -/
def withDomain (region : AtCoordinates curve coordinates anchor) :
    (inverse : Inverse region) × Domain inverse :=
  let inverse := ofRegion region
  ⟨inverse, Domain.ofInverse inverse⟩

end Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Neighborhood.AtCoordinates.Inverse
