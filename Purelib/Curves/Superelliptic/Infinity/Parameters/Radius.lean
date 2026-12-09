module

public import Purelib.Curves.Superelliptic.Infinity.Coordinates.Powers
public import Purelib.Curves.Superelliptic.Infinity.Reciprocal
public import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
public import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.Curves.Superelliptic.Basic
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Automatic parameter-radius payments

The retained movement and arithmetic branches select the same original
outer-radius cache before parameter-root or component callbacks.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Track.Neighborhood (Coordinates)
open Purelib.RootIsolation.Progressive.Power.Frame
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {extra : Option (List Fraction.Rational)}

/-- Keep the original movement widths before the supplied additional widths.

When no additional widths are supplied, the original list is returned
directly. Otherwise its entries precede every additional entry in order.
-/
@[expose] def combinedWidths (movement : List Fraction.Rational)
    (additional : Option (List Fraction.Rational)) : List Fraction.Rational :=
  match additional with
  | none => movement
  | some widths => movement ++ widths

/-- Every original movement width occurs in the combined list. -/
theorem combinedWidths_movement {movement : List Fraction.Rational}
    {additional : Option (List Fraction.Rational)} {width : Fraction.Rational}
    (member : width ∈ movement) : width ∈ combinedWidths movement additional := by
  cases additional with
  | none => exact member
  | some widths => exact Data.List.Membership.mem_append.mpr (Or.inl member)

/-- Every supplied additional width occurs in the combined list. -/
theorem combinedWidths_additional {movement widths : List Fraction.Rational} {width : Fraction.Rational}
    (member : width ∈ widths) : width ∈ combinedWidths movement (some widths) :=
  Data.List.Membership.mem_append.mpr (Or.inr member)

namespace AlignedOuterRadius

/-- The same outer-radius result indexed by the actual saved movement widths.

This exact final-field view retains the original movement value and its
ordered width list. It adds no data and leaves the outer-radius equations
and bounds with their original owner.
-/
@[expose] def Radius (retained : ReciprocalPreparation charts rows start)
    {requested : Nat} {powers : LeadingPowers charts} (movement : PowerPayments powers requested)
    (additional : Option (List Fraction.Rational)) : Type :=
  OuterRadius retained (some (combinedWidths movement.widths.val additional))

end AlignedOuterRadius

/-- Actual leading-power owners, their internally paid moving widths and the same resulting outer-radius cache.

The dependent product retains the original root family, its per-component
movement requests and the one outer-radius result computed from their
actual saved widths.
-/
@[expose] def AlignedOuterRadius (retained : ReciprocalPreparation charts rows start) (requested : Nat) :=
  (powers : LeadingPowers charts) ×
    (movement : PowerPayments powers requested) ×
      (additional : Option (List Fraction.Rational)) ×
        AlignedOuterRadius.Radius retained movement additional

/-- Pay all actual moving leading-power classes before constructing an ordinary source grid.

The saved polynomial, slopes and source margins are consumed as values.
The original ramification family and component requests are prepared once,
and one outer minimum pays their widths and the supplied additional widths.
-/
def prepareAlignedOuterRadiusWithWidths (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (start : Nat) (retained : ReciprocalPreparation charts rows start)
    (two : 2 ≤ curve.ramificationDivisor) (_baseTwo : 2 ≤ curve.infinityBasePower) (requested : Nat)
    (additional : Option (List Fraction.Rational))
    (additionalPositive : match additional with
      | none => True
      | some widths => ∀ width ∈ widths, 0 < width) :
    AlignedOuterRadius retained requested := by
  let powers := prepareLeadingPowers prepared charts two
  let polynomial := retained.polynomial
  let slopes := fun component : Fin prepared.components.components.length =>
    let original := retained.slope component
    (⟨original.val, original.property.1.trans
      (congrArg (fun polynomial : CoefficientPolynomial =>
        Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial (charts.coordinates component).box)
          polynomial.property).symm, original.property.2⟩ :
      {value : Fraction.Rational // value = Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial.val
        (charts.coordinates component).box ∧ 0 < value})
  let margins := fun component : Fin prepared.components.components.length => retained.margin component
  let movement := preparePowerPayments curve prepared charts powers polynomial slopes margins requested
  have combinedPositive : ∀ width ∈ combinedWidths movement.widths.val additional, 0 < width := by
    intro width member
    cases additional with
    | none => exact movement.widths_positive width member
    | some widths =>
        cases Data.List.Membership.mem_append.mp member with
        | inl original => exact movement.widths_positive width original
        | inr added => exact additionalPositive width added
  let radius := prepareOuterRadiusWithWidths curve prepared charts rows start retained
    (combinedWidths movement.widths.val additional) combinedPositive
  exact ⟨powers, movement, additional, radius⟩

/-- Pay the original movement widths without additional widths. -/
def prepareAlignedOuterRadius (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (start : Nat) (retained : ReciprocalPreparation charts rows start)
    (two : 2 ≤ curve.ramificationDivisor) (baseTwo : 2 ≤ curve.infinityBasePower) (requested : Nat) :
    AlignedOuterRadius retained requested :=
  prepareAlignedOuterRadiusWithWidths curve prepared charts rows start retained two baseTwo requested none True.intro

namespace AlignedOuterRadius

variable {requested : Nat}

/-- Read the SAME retained ramification-degree Family and actual component-origin selections. -/
@[expose] def powers (retainedRadius : AlignedOuterRadius retained requested) :
    LeadingPowers charts := retainedRadius.1

/-- Read the SAME actual cached-state, scalar and independent Search payments. -/
@[expose] def movement (retainedRadius : AlignedOuterRadius retained requested) :
    PowerPayments retainedRadius.powers requested := retainedRadius.2.1

/-- Read the additional widths retained with the movement payment. -/
@[expose] def additional (retainedRadius : AlignedOuterRadius retained requested) :
    Option (List Fraction.Rational) := retainedRadius.2.2.1

/-- Read the same outer-radius result paying both retained width lists. -/
@[expose] def radius (retainedRadius : AlignedOuterRadius retained requested) :
    OuterRadius retained (some (combinedWidths retainedRadius.movement.widths.val retainedRadius.additional)) :=
  retainedRadius.2.2.2

end AlignedOuterRadius

/-- The seed-only outer cache in the genuine one-component or reciprocal cases, or the internally aligned cache.

The arithmetic branch retains its own original payment value. The mixed
branch also retains the complete leading-power family and the spatial
requests used to compute that same radius.
-/
@[expose] def ParameterRadius (retained : ReciprocalPreparation charts rows start) (requested : Nat) :=
  PSum {_value : (widthOption : Option (List Fraction.Rational)) × OuterRadius retained widthOption //
      curve.ramificationDivisor = 1 ∨ curve.infinityBasePower = 1}
    (AlignedOuterRadius retained requested)

/-- Construct the outer radius for the supplied optional width list. -/
private def prepareOuterRadiusOptional (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (start : Nat) (retained : ReciprocalPreparation charts rows start)
    (additional : Option (List Fraction.Rational))
    (positive : match additional with
      | none => True
      | some widths => ∀ width ∈ widths, 0 < width) : OuterRadius retained additional := by
  cases additional with
  | none => exact prepareOuterRadius curve prepared charts rows start retained
  | some widths => exact prepareOuterRadiusWithWidths curve prepared charts rows start retained widths positive

/-- Construct the automatic outer payment without a caller-supplied analytic or component-alignment certificate.

The reciprocal and one-component cases use the original seed constructor.
Only the mixed higher-power case prepares the original leading-power family
and spatial payments. Each branch pays the supplied additional widths in its
single retained radius result.
-/
def prepareParameterRadiusWithWidths (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (start : Nat) (retained : ReciprocalPreparation charts rows start)
    (requested : Nat) (additional : Option (List Fraction.Rational))
    (additionalPositive : match additional with
      | none => True
      | some widths => ∀ width ∈ widths, 0 < width) : ParameterRadius retained requested := by
  if baseOne : curve.infinityBasePower = 1 then
    let radius := prepareOuterRadiusOptional curve prepared charts rows start retained additional additionalPositive
    exact PSum.inl ⟨⟨additional, radius⟩, Or.inr baseOne⟩
  else if divisorOne : curve.ramificationDivisor = 1 then
    let radius := prepareOuterRadiusOptional curve prepared charts rows start retained additional additionalPositive
    exact PSum.inl ⟨⟨additional, radius⟩, Or.inl divisorOne⟩
  else
    have arithmetic : ∀ value : Nat, 0 < value → value ≠ 1 → 2 ≤ value := by
      intro value positive different
      omega0
    let radius := prepareAlignedOuterRadiusWithWidths curve prepared charts rows start retained
      (arithmetic _ curve.ramificationDivisor_pos divisorOne)
      (arithmetic _ curve.infinityBasePower_pos baseOne) requested additional additionalPositive
    exact PSum.inr radius

/-- Construct the original automatic outer payment without additional widths. -/
def prepareParameterRadius (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (start : Nat) (retained : ReciprocalPreparation charts rows start)
    (requested : Nat) : ParameterRadius retained requested :=
  prepareParameterRadiusWithWidths curve prepared charts rows start retained requested none True.intro

namespace ParameterRadius

variable {requested : Nat}

/-- Read the actual additional widths retained by the selected arithmetic branch. -/
@[expose] def additional (radius : ParameterRadius retained requested) : Option (List Fraction.Rational) :=
  match radius with
  | PSum.inl original => original.val.1
  | PSum.inr aligned => aligned.additional

/-- Read the complete optional width list used by the selected outer payment. -/
@[expose] def extraWidths (radius : ParameterRadius retained requested) : Option (List Fraction.Rational) :=
  match radius with
  | PSum.inl original => original.val.1
  | PSum.inr aligned => some (combinedWidths aligned.movement.widths.val aligned.additional)

/-- Read the SAME actual outer cache from either arithmetic branch without preparing any radius again. -/
@[expose] def payment (radius : ParameterRadius retained requested) : OuterRadius retained radius.extraWidths :=
  match radius with
  | PSum.inl original => original.val.2
  | PSum.inr aligned => aligned.radius

/-- The same outer payment bounds every retained additional width.

The width is read from the supplied additional list of the selected branch.
In the mixed branch its membership follows through the original combined list.
-/
theorem inner_le_additional (radius : ParameterRadius retained requested)
    {widths : List Fraction.Rational} (same : radius.additional = some widths)
    {width : Fraction.Rational} (member : width ∈ widths) : radius.payment.inner.val ≤ width := by
  cases radius with
  | inl original =>
      rcases original with ⟨⟨additional, payment⟩, _branch⟩
      cases additional with
      | none => cases same
      | some retainedWidths =>
          change some retainedWidths = some widths at same
          cases same
          exact payment.inner_le_extra member
  | inr aligned =>
      rcases aligned with ⟨powers, movement, additional, payment⟩
      cases additional with
      | none => cases same
      | some retainedWidths =>
          change some retainedWidths = some widths at same
          cases same
          exact payment.inner_le_extra (combinedWidths_additional member)

end ParameterRadius

/-- The automatic constructor retains exactly the supplied additional widths. -/
theorem prepareParameterRadiusWithWidths_additional (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (start : Nat) (retained : ReciprocalPreparation charts rows start)
    (requested : Nat) (additional : Option (List Fraction.Rational))
    (positive : match additional with
      | none => True
      | some widths => ∀ width ∈ widths, 0 < width) :
    (prepareParameterRadiusWithWidths curve prepared charts rows start retained requested
      additional positive).additional = additional := by
  unfold prepareParameterRadiusWithWidths
  let read := fun radius : ParameterRadius retained requested => radius.additional
  by_cases baseOne : curve.infinityBasePower = 1
  · exact (congrArg read (dite_eq_left baseOne)).trans rfl
  · refine (congrArg read (dite_eq_right baseOne)).trans ?_
    by_cases divisorOne : curve.ramificationDivisor = 1
    · exact (congrArg read (dite_eq_left divisorOne)).trans rfl
    · exact (congrArg read (dite_eq_right divisorOne)).trans rfl

/-- The automatic reciprocal branch retains the original seed-only optional-width index. -/
theorem prepareParameterRadius_extraWidths_of_base_one (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (start : Nat) (retained : ReciprocalPreparation charts rows start)
    (requested : Nat) (one : curve.infinityBasePower = 1) :
    (prepareParameterRadius curve prepared charts rows start retained requested).extraWidths = none := by
  unfold prepareParameterRadius prepareParameterRadiusWithWidths
  exact (congrArg (fun radius : ParameterRadius retained requested => radius.extraWidths)
    (dite_eq_left one)).trans rfl

/-- The automatic one-component branch retains the original seed-only optional-width index. -/
theorem prepareParameterRadius_extraWidths_of_divisor_one (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (start : Nat) (retained : ReciprocalPreparation charts rows start)
    (requested : Nat) (one : curve.ramificationDivisor = 1) :
    (prepareParameterRadius curve prepared charts rows start retained requested).extraWidths = none := by
  by_cases baseOne : curve.infinityBasePower = 1
  · exact prepareParameterRadius_extraWidths_of_base_one curve prepared charts rows start retained requested baseOne
  · unfold prepareParameterRadius prepareParameterRadiusWithWidths
    let read := fun radius : ParameterRadius retained requested => radius.extraWidths
    exact (congrArg read (dite_eq_right baseOne)).trans
      ((congrArg read (dite_eq_left one)).trans rfl)


end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end
