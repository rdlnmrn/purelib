module

public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.PaidSample
public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.Observation.Path
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames.Selection.SampleFloor
import Purelib.Data.Nat.Order
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

/-!
# Quadrance along the actual paid orbit tail and rim route

The paid sample's box comparison starts at the saved sample-floor
comparison's left index. Convexity uses that same fixed right root
throughout the moving half. The rim half has the original strip floor.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial
namespace OrbitFrameAnchor.PaidSample

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Charts.Infinity.Attachment.OwnerCorrespondence (Anchored ComponentAnchorOrdinary)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

/-- Zero is at most two in the rationals. -/
private theorem zero_le_two : (0 : Rational) ≤ 2 := by decide

/-- Doubling one half equals one in the rationals. -/
private theorem two_mul_half : (2 : Rational) * (1 / 2) = 1 := by decide

/-- Two times one minus one equals one in the rationals. -/
private theorem two_mul_one_sub_one : (2 : Rational) * 1 - 1 = 1 := by decide

/-- Four is positive in the rationals. -/
private theorem zero_lt_four : (0 : Rational) < 4 := by decide

/-- A natural number is at most its maximum with another natural number. -/
private theorem le_max_left_nat (a b : Nat) : a ≤ max a b :=
  Eq.mp (congrArg (fun index : Nat => a ≤ index) (Nat.Order.max_eq_natMax a b).symm)
    (Nat.Order.le_max_left a b)

/-- Rescaling the first half of the unit interval stays in the unit interval. -/
private theorem first_half_unit {time : Rational} (unit : 0 ≤ time ∧ time ≤ 1) (first : time ≤ 1 / 2) :
    0 ≤ 2 * time ∧ 2 * time ≤ 1 :=
  ⟨Arithmetic.mul_nonneg_direct zero_le_two unit.1,
    (Arithmetic.mul_le_mul_of_nonneg_left_direct first zero_le_two).trans_eq two_mul_half⟩

/-- Rescaling the second half of the unit interval stays in the unit interval. -/
private theorem second_half_unit {time : Rational} (unit : 0 ≤ time ∧ time ≤ 1) (second : ¬ time ≤ 1 / 2) :
    0 ≤ 2 * time - 1 ∧ 2 * time - 1 ≤ 1 :=
  ⟨Arithmetic.sub_nonneg_direct
      (two_mul_half.symm.trans_le
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.lt_of_not_ge_direct second).le zero_le_two)),
    (Arithmetic.sub_le_sub_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct unit.2 zero_le_two) 1).trans_eq two_mul_one_sub_one⟩

/-- Transfer a line quadrance lower bound to the moving observation connector at any stage. -/
private theorem paidObservation_lower_of_line
    {sampler : GeometricApproximation} {paidIndex : Nat}
    {tail : {value : GeometricApproximation // value = sampler.tail paidIndex}}
    {orbitBox bankBox : Box} {anchorRe lower : Rational}
    (observation : PaidObservation sampler paidIndex tail orbitBox bankBox anchorRe)
    {time : Rational} (stage : Nat)
    (lineBound : lower ≤ normSq (Affine.line (sampler.sample (max paidIndex stage))
      (sampler.sample paidIndex - sampler.sample (max paidIndex stage)) time)) :
    lower ≤ normSq ((PaidObservation.toPointInput observation time).sample stage) := by
  have first : tail.val.sample stage = sampler.sample (max paidIndex stage) :=
    (congrArg (fun program : GeometricApproximation => program.sample stage) tail.property).trans
      (sampler.tail_sample paidIndex stage)
  have sampleRead := (PaidObservation.toPointInput_sample observation time stage).trans
    (congrArg₂ (fun first last : Canonical => Affine.line first (last - first) time)
      first observation.1.property.2)
  exact lineBound.trans_eq (congrArg normSq sampleRead.symm)

/-- Combine the moving-half and collar-half bounds of the concatenated rim input at any stage. -/
private theorem rim_branch_bounds (box : Box) (moving radial : GeometricApproximation)
    (lower neck : Rational) (lowerPositive : 0 < lower) (neckPositive : 0 < neck)
    (time : Rational) (stage : Nat)
    (onFirst : time ≤ 1 / 2 →
      box.Contains (moving.sample stage) ∧ lower ≤ normSq (moving.sample stage))
    (onSecond : ¬ time ≤ 1 / 2 →
      box.Contains (radial.sample stage) ∧ neck ≤ normSq (radial.sample stage)) :
    let point := (if time ≤ 1 / 2 then moving else radial).sample stage
    let bound := min lower neck
    box.Contains point ∧ 0 < bound ∧ bound ≤ normSq point := by
  have positive : 0 < min lower neck := Basic.lt_min lowerPositive neckPositive
  by_cases first : time ≤ 1 / 2
  · have branch := onFirst first
    have pt : (if time ≤ 1 / 2 then moving else radial).sample stage = moving.sample stage :=
      congrArg (fun program : GeometricApproximation => program.sample stage) (ite_eq_left first)
    exact ⟨Eq.mpr (congrArg box.Contains pt) branch.1, positive,
      (Basic.min_le_left lower neck).trans (branch.2.trans_eq (congrArg normSq pt.symm))⟩
  · have branch := onSecond first
    have pt : (if time ≤ 1 / 2 then moving else radial).sample stage = radial.sample stage :=
      congrArg (fun program : GeometricApproximation => program.sample stage) (ite_eq_right first)
    exact ⟨Eq.mpr (congrArg box.Contains pt) branch.1, positive,
      (Basic.min_le_right lower neck).trans (branch.2.trans_eq (congrArg normSq pt.symm))⟩

attribute [local irreducible]
  RootProducts RootProducts.components ComponentCoordinates Components Components.loop
  Curve.RowPolynomials Deck.Orbit.box
  PaidObservation PaidObservation.toPointInput PaidObservation.collarSelection

set_option cleanup.letToHave false in
/-- Closed statement that the original comparison keeps every sample of the moving connector above its paid floor. -/
@[expose] public def toPointInput_lowerStatement : Prop :=
  ∀ {sheets : Nat} {input : CoprimeCurve sheets} {prepared : RootProducts input.toCurve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector input.toCurve.differentialDimension}
    {rows : input.toCurve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods input.toCurve} {higher : 1 < input.toCurve.polynomial.natDegree}
    {movementStart requested : Nat}
    {saved : BoundaryGrid retained neighborhoods higher movementStart} {source : Fin saved.sources.positions.length}
    {target : ComponentPoint.CacheHeader saved saved.payment source requested Subdivision.Endpoint.last}
    {sampler : GeometricApproximation} {selection : target.Selection sampler}
    {programStart rootStart bankStart floorIndex : Nat} {bankBox orbitBox : Box}
    {middle : {value : Box // saved.payment.box.StrictInterior value ∧ value.StrictInterior orbitBox}}
    {anchorRe : Rational}
    (floor : ComponentPoint.CacheHeader.Selection.PaidSampleFloor target sampler selection programStart rootStart),
    floor.val.leftIndex ≤ floorIndex →
    ∀ (sample : PaidSample target sampler selection floorIndex bankStart orbitBox bankBox middle anchorRe)
      {time : Rational},
      0 ≤ time ∧ time ≤ 1 →
      ∀ (stage : Nat),
        target.parameterFloor / 4 ≤ normSq ((PaidObservation.toPointInput sample.2 time).sample stage)

set_option cleanup.letToHave false in
/-- The original comparison keeps every sample of the moving connector above its paid quadrance floor.

The first sample and each clamped tail stage are later than the same
sample-floor comparison. The retained positive root on its right pays
the entire affine segment between those two actual observations.
-/
public theorem toPointInput_lower : toPointInput_lowerStatement :=
  fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ target sampler selection _ _ _ _ _ _ _ _}
    floor firstPaid sample {_} unit stage =>
    have paid : floor.val.leftIndex ≤ sample.1.1.val.leftIndex :=
      Nat.le_trans firstPaid sample.1.1.val.left_ge
    paidObservation_lower_of_line sample.2 stage
      (ComponentPoint.CacheHeader.Selection.line_lower target sampler selection floor
        (max sample.1.1.val.leftIndex stage) sample.1.1.val.leftIndex
        (paid.trans (le_max_left_nat sample.1.1.val.leftIndex stage)) paid unit)

set_option cleanup.letToHave false in
/-- The selected collar keeps the original concatenated input in the same inverse bank.

A paid lower bound on the original moving half and the retained strip's
neck bound pay the two halves of the same ordered connector.
-/
private theorem toRimInput_bounds_of_paid {sheets : Nat} {input : CoprimeCurve sheets} (sheet : Fin sheets)
    {components : Components input.toCurve}
    {anchored : {value : Anchored input sheet // value.val.loop = components.loop}} {contactStart : Nat}
    (contact : ComponentAnchorOrdinary components anchored contactStart)
    (outerRadius : contact.2.1.geometry.outerRadius = (contact.1.val.radius + contact.1.val.bank.radius) / 2)
    {sampler : GeometricApproximation} {paidIndex : Nat}
    {tail : {value : GeometricApproximation // value = sampler.tail paidIndex}} {bankBox : Box}
    (observation : PaidObservation sampler paidIndex tail
      (Deck.Orbit.box components.loop.phase.phase.selected sheet) bankBox anchored.val.val.point.re)
    (lower : Rational) (lowerPositive : 0 < lower)
    (movingLower : ∀ {time : Rational}, 0 ≤ time ∧ time ≤ 1 → ∀ stage,
      lower ≤ normSq ((PaidObservation.toPointInput observation time).sample stage))
    {time : Rational} (unit : 0 ≤ time ∧ time ≤ 1) (stage : Nat) :
    let point := (PaidObservation.toRimInput contact observation time).sample stage
    let bound := min lower (contact.2.1.geometry.neck ^ 2)
    (input.toCurve.infinityInverseCoordinates sheet).box.Contains point ∧ 0 < bound ∧ bound ≤ normSq point :=
  rim_branch_bounds (input.toCurve.infinityInverseCoordinates sheet).box
    (PaidObservation.toPointInput observation (2 * time))
    (contact.2.1.exteriorRadialInput
      (PaidObservation.collarSelection observation contact.1.val contact.1.property.2.1) (2 * time - 1))
    lower (contact.2.1.geometry.neck ^ 2) lowerPositive
    (Arithmetic.pow_pos_direct contact.2.1.geometry.neck_positive 2) time stage
    (fun first =>
      have halfUnit := first_half_unit unit first
      ⟨Deck.Orbit.input_inside components.loop.phase.phase.selected sheet
        (PaidObservation.toPointInput_orbit observation halfUnit stage),
        movingLower halfUnit stage⟩)
    (fun second =>
      have halfUnit := second_half_unit unit second
      let selected := PaidObservation.collarSelection observation contact.1.val contact.1.property.2.1
      have paid := contact.2.1.exteriorRadial_bounds selected
        (PaidObservation.outer_inside contact outerRadius observation) halfUnit stage
      ⟨paid.1.contains, paid.2⟩)

attribute [local irreducible] PaidObservation.toRimInput

set_option cleanup.letToHave false in
/-- Closed statement that the concatenated input stays in the original infinity bank with a uniform positive floor. -/
@[expose] public def toRimInput_boundsStatement : Prop :=
  ∀ {sheets : Nat} {input : CoprimeCurve sheets} {prepared : RootProducts input.toCurve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector input.toCurve.differentialDimension}
    {rows : input.toCurve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods input.toCurve} {higher : 1 < input.toCurve.polynomial.natDegree}
    {movementStart requested : Nat}
    {saved : BoundaryGrid retained neighborhoods higher movementStart} {source : Fin saved.sources.positions.length}
    {target : ComponentPoint.CacheHeader saved saved.payment source requested Subdivision.Endpoint.last}
    {sampler : GeometricApproximation} {selection : target.Selection sampler}
    {programStart rootStart bankStart floorIndex : Nat} {bankBox : Box}
    (sheet : Fin sheets)
    {anchored : {value : Anchored input sheet // value.val.loop = prepared.components.loop}} {contactStart : Nat}
    (contact : ComponentAnchorOrdinary prepared.components anchored contactStart),
    contact.2.1.geometry.outerRadius = (contact.1.val.radius + contact.1.val.bank.radius) / 2 →
    ∀ (floor : ComponentPoint.CacheHeader.Selection.PaidSampleFloor target sampler selection programStart rootStart),
      floor.val.leftIndex ≤ floorIndex →
      ∀ (middle : {value : Box // saved.payment.box.StrictInterior value ∧
          value.StrictInterior (Deck.Orbit.box prepared.components.loop.phase.phase.selected sheet)})
        (sample : PaidSample target sampler selection floorIndex bankStart
          (Deck.Orbit.box prepared.components.loop.phase.phase.selected sheet) bankBox middle
          anchored.val.val.point.re)
        {time : Rational},
        0 ≤ time ∧ time ≤ 1 →
        ∀ (stage : Nat),
          let point := (PaidObservation.toRimInput contact sample.2 time).sample stage
          let bound := min (target.parameterFloor / 4) (contact.2.1.geometry.neck ^ 2)
          (input.toCurve.infinityInverseCoordinates sheet).box.Contains point ∧ 0 < bound ∧ bound ≤ normSq point

set_option cleanup.letToHave false in
/-- The concatenated input stays in the original infinity bank with a uniform positive quadrance floor.

The original orbit box pays the moving half and the selected collar
strip pays the other half. Its retained first sample gives the exact
join at the shared rational input.
-/
public theorem toRimInput_bounds : toRimInput_boundsStatement :=
  fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ target _ _ _ _ _ _ _}
    sheet {_ _} contact outerRadius floor firstPaid _middle sample {_} unit stage =>
    toRimInput_bounds_of_paid sheet contact outerRadius sample.2 (target.parameterFloor / 4)
      (Field.div_pos_direct target.parameterFloor_positive zero_lt_four)
      (fun unit stage => toPointInput_lower floor firstPaid sample unit stage) unit stage

end OrbitFrameAnchor.PaidSample
end SourcePayments.Radial
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
