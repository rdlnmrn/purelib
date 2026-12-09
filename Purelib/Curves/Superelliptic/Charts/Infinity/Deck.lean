module

import Purelib.Curves.Superelliptic.Charts.Infinity.Neighborhoods
public import Purelib.Curves.Superelliptic.Charts.Infinity.Map
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Substitution
public import Purelib.RootIsolation.Power.Unit.Nonidentity
public import Purelib.RootIsolation.Power.Unit.Circuit.Phase
public import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.Value
public import Purelib.Approximation.Gaussian.Name.Coherent.Power.Unit
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Riemann.Readings.PreparedObservationNeighborhoods
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Data.Rat.Fraction
open Purelib.RootIsolation.Power.Track.Neighborhood

/-!
# Unit-phase changes of the retained infinity parameter

The original finite unit-root owners construct a nonidentity phase. Its
actual coherent power equation preserves the balanced infinity polynomial.
A computed positive square pays the phase's retained sample bound, placing
both original and rotated parameters in the same original inverse chart.
The retained inverse caches then have operationally equal unit values.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Deck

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
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods

variable {sheets : Nat}

/-- A nonidentity phase indexed by the original unit-root family for the curve's sheet count. -/
@[expose] def Phase (curve : CoprimeCurve sheets) : Type :=
  Power.Unit.Nonidentity curve.toCurve.rootDegree
    (Power.Unit.owners curve.toCurve.rootDegree curve.toCurve.sheetsAtLeastTwo)

/-- Construct the retained nonidentity unit phase from the original complete finite owner family. -/
@[expose] def phase (curve : CoprimeCurve sheets) : Phase curve :=
  Power.Unit.Nonidentity.ofOwners curve.toCurve.rootDegree curve.toCurve.sheetsAtLeastTwo
    (Power.Unit.owners curve.toCurve.rootDegree curve.toCurve.sheetsAtLeastTwo)

/-- Prepare a unit phase from the original identity owner's successor under the certified positive power circuit.

The original curve supplies its same sheet degree and nontrivial count.
The preparation retains one complete unit isolation, the exact identity
owner and its actual circuit-successor phase with the original index law.
-/
def circuitPhase (curve : CoprimeCurve sheets) :
    Power.Unit.Circuit.Phase curve.toCurve.rootDegree curve.toCurve.sheetsAtLeastTwo :=
  Power.Unit.Circuit.Phase.ofDegree curve.toCurve.rootDegree curve.toCurve.sheetsAtLeastTwo

variable {curve : CoprimeCurve sheets}

/-- Rotate the original parameter samples using the same retained unit-phase observations. -/
@[expose] def parameter (selected : Phase curve) (input : GeometricApproximation) : GeometricApproximation :=
  selected.geometric.mul input

/-- The rotated parameter's actual samples retain the original phase and input's positive quadrance floors.

The phase samples remain possible in its original unit-root process. Each
input sample remains possible in the original geometric process. Their exact
sample product therefore pays the product of those retained floors.
-/
@[expose] def parameterPossibleApart (selected : Phase curve) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation (parameter selected input).toApproximation).name.process :=
  (parameter selected input).possibleApart (selected.apart.certificate.lowerSq * apart.lowerSq)
    (Order.Arithmetic.mul_pos_direct selected.apart.certificate.positive apart.positive) (by
      intro index
      have phaseBound := selected.apart.certificate.lower
        (Process.Sampling.stateAt selected.value.name.process selected.value.name.state index)
        (selected.value.name.process.possible_inside
          (Process.Sampling.witnessAt_possible selected.value.name.process selected.value.name.state index))
      have inputBound := apart.lower (show (CoherentNamed.ofApproximation input.toApproximation).name.process.State
        from index) (show input.toApproximation.Possible index (input.sample index) from
          input.toApproximation.sample_possible index)
      change selected.apart.certificate.lowerSq ≤ Gaussian.Norm.Basic.normSq (selected.geometric.sample index)
        at phaseBound
      change apart.lowerSq ≤ Gaussian.Norm.Basic.normSq (input.sample index) at inputBound
      rw [parameter, GeometricApproximation.mul_sample, Gaussian.Norm.Basic.normSq_mul]
      exact (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct phaseBound apart.positive.le).trans
        (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct inputBound
          (Gaussian.Norm.Basic.normSq_nonneg (selected.geometric.sample index))))

/-- The prepared rotated parameter agrees with multiplication of the same original phase and prepared input.

Both preparations retain their actual geometric sample programs. The
synchronized product bridge and original phase-name comparison identify
the product without replacing any rational phase sample by an exact unit.
-/
@[expose] def preparedParameter_equivalent (selected : Phase curve) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    NamedEquivalent ((parameter selected input).prepared (parameterPossibleApart selected input apart)).name
      (CoherentNamed.mul selected.value (input.prepared apart)).name := by
  let phaseName := CoherentNamed.ofApproximation selected.geometric.toApproximation
  let inputName := CoherentNamed.ofApproximation input.toApproximation
  have product := Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
    selected.geometric.toApproximation input.toApproximation (parameter selected input).toApproximation
    (fun index => selected.geometric.mul_sample input index)
  have originals := Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
    phaseName selected.value inputName (input.prepared apart)
    (GeometricApproximation.ofNamed_equivalent selected.value.name) (input.preparedEquivalent apart)
  exact ((parameter selected input).preparedEquivalent (parameterPossibleApart selected input apart)).symm.trans
    (product.symm.trans originals)

/-- Multiplying a parameter by a phase whose primitive base power is one preserves its affine base.
The prepared product and unit equation may come from any power of the retained phase. -/
def base_equivalent_of_phase (curve : Curve sheets) (input rotated : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (rotatedApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation rotated.toApproximation).name.process)
    (phase : CoherentNamed) (phaseApart : Name.Basic.Named.Apart phase.name)
    (product : NamedEquivalent (rotated.prepared rotatedApart).name
      (CoherentNamed.mul phase (input.prepared apart)).name)
    (unit : NamedEquivalent (Name.Coherent.Power.namedPower phase curve.infinityBasePower).name
      (CoherentNamed.Coherence.exact 1).name) :
    NamedEquivalent (Infinity.progressiveBase curve rotated rotatedApart).name
      (Infinity.progressiveBase curve input apart).name := by
  let base := Infinity.baseOfParameter curve (input.prepared apart) (input.preparedApart apart)
  have separated := CoherentNamed.divPower.by_product (CoherentNamed.Coherence.exact 1) (rotated.prepared rotatedApart)
    phase (input.prepared apart) (rotated.preparedApart rotatedApart) phaseApart (input.preparedApart apart)
    product curve.infinityBasePower
  have unchanged := separated.trans (CoherentNamed.divPower.by_unit_power base phase phaseApart curve.infinityBasePower
    unit)
  exact (Infinity.preparedBase_equivalent curve rotated rotatedApart).symm.trans
    (unchanged.trans (Infinity.preparedBase_equivalent curve input apart))

/-- The actual prepared affine x name is invariant under the original unit-phase parameter change.

The same product-division law retains both parameter preparations and the
original phase apartness. Coprimality makes the primitive base power the
sheet count, whose original phase power is operationally the exact unit.
-/
@[expose] def base_equivalent (selected : Phase curve) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    NamedEquivalent
      (Infinity.progressiveBase curve.toCurve (parameter selected input)
        (parameterPossibleApart selected input apart)).name
      (Infinity.progressiveBase curve.toCurve input apart).name := by
  have unit : NamedEquivalent (Name.Coherent.Power.namedPower selected.value curve.toCurve.infinityBasePower).name
      (CoherentNamed.Coherence.exact 1).name := by
    rw [curve.infinityBasePower_eq]
    exact selected.namedEquation
  exact base_equivalent_of_phase curve.toCurve input (parameter selected input) apart
    (parameterPossibleApart selected input apart) selected.value selected.apart
    (preparedParameter_equivalent selected input apart) unit

/-- A positive common parameter radius paying the original chart and the phase's actual sample bound. -/
@[expose] def radius (selected : Phase curve) (sheet : Fin sheets) : Fraction.Rational :=
  let coordinates := curve.toCurve.infinityInverseCoordinates sheet
  min coordinates.radius
    (variationRadius (4 * coordinates.radius ^ 2) selected.geometric.centerBound)

/-- The retained phase bound and original positive chart radius give a positive common radius. -/
theorem radius_positive (selected : Phase curve) (sheet : Fin sheets) : 0 < radius selected sheet :=
  Fraction.Order.Basic.lt_min (curve.toCurve.infinityInverseCoordinates sheet).radius_positive
    (variationRadius_positive
      (Order.Arithmetic.mul_pos_direct (by decide)
        (Order.Arithmetic.pow_pos_direct
          (curve.toCurve.infinityInverseCoordinates sheet).radius_positive 2))
      selected.geometric.centerBound_nonneg)

/-- The common radius retains the original infinity chart's own radius bound. -/
theorem radius_le_original (selected : Phase curve) (sheet : Fin sheets) :
    radius selected sheet ≤ (curve.toCurve.infinityInverseCoordinates sheet).radius :=
  Fraction.Order.Basic.min_le_left _ _

/-- The common radius pays the retained phase's scaled squared-diagonal budget. -/
theorem radius_le_variation (selected : Phase curve) (sheet : Fin sheets) :
    radius selected sheet ≤ variationRadius
      (4 * (curve.toCurve.infinityInverseCoordinates sheet).radius ^ 2) selected.geometric.centerBound :=
  Fraction.Order.Basic.min_le_right _ _

/-- The original infinity origin with the computed common parameter radius. -/
@[expose] def box (selected : Phase curve) (sheet : Fin sheets) : Box :=
  Box.Square.Centered.BoxTransport.centeredBox 0 (radius selected sheet) (radius_positive selected sheet).le

/-- The computed common parameter box contains the original infinity origin. -/
theorem origin_inside (selected : Phase curve) (sheet : Fin sheets) : (box selected sheet).Contains 0 :=
  centeredBox_center 0 (radius_positive selected sheet).le

/-- The computed common parameter box is a proper positive square. -/
theorem box_proper (selected : Phase curve) (sheet : Fin sheets) : (box selected sheet).Proper :=
  centeredBox_proper 0 (radius_positive selected sheet)

/-- Every original parameter in the common box remains in its exact retained infinity chart. -/
theorem input_inside (selected : Phase curve) (sheet : Fin sheets) {point : Gaussian.Basic.Canonical}
    (inside : (box selected sheet).Contains point) :
    (curve.toCurve.infinityInverseCoordinates sheet).box.Contains point :=
  (centeredBox_refines 0 (radius_positive selected sheet).le
    (curve.toCurve.infinityInverseCoordinates sheet).radius_positive.le
    (radius_le_original selected sheet)).contains inside

/-- Every rotated parameter sample in the common box stays in the same original infinity chart.

The proof uses the retained phase sample bound, rather than asserting that
individual rational phase samples have exact unit norm. The computed radius
pays this bound against the original chart's squared half-width.
-/
theorem parameter_inside (selected : Phase curve) (sheet : Fin sheets) (input : GeometricApproximation)
    (index : Nat) (inside : (box selected sheet).Contains (input.sample index)) :
    (curve.toCurve.infinityInverseCoordinates sheet).box.Contains ((parameter selected input).sample index) := by
  have distance := (box selected sheet).normSq_sub_le_diagonalSq inside (origin_inside selected sheet)
  rw [Gaussian.Basic.sub_zero, box, Box.Square.Centered.BoxTransport.centeredBox_diagonalSq] at distance
  have bounded := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
    (selected.geometric.sample_bounded index) (Gaussian.Norm.Basic.normSq_nonneg (input.sample index))
  have movement := bounded.trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct distance selected.geometric.centerBound_nonneg)
  have paid := variation_error_le_quarter selected.geometric.centerBound_nonneg
    (radius_positive selected sheet).le (radius_le_variation selected sheet)
  have quarter : (4 * (curve.toCurve.infinityInverseCoordinates sheet).radius ^ 2) / 4 =
      (curve.toCurve.infinityInverseCoordinates sheet).radius ^ 2 := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    calc
      (4 * (curve.toCurve.infinityInverseCoordinates sheet).radius ^ 2) * (4 : Fraction.Rational)⁻¹ =
          (4 * (4 : Fraction.Rational)⁻¹) * (curve.toCurve.infinityInverseCoordinates sheet).radius ^ 2 := by ring1
      _ = (curve.toCurve.infinityInverseCoordinates sheet).radius ^ 2 := by
        rw [Fraction.Field.mul_inv_cancel 4 (by decide), Fraction.Field.one_mul]
  apply Box.Square.Centered.centeredBox_contains_of_normSq_sub_le
    (curve.toCurve.infinityInverseCoordinates sheet).radius_positive.le
  change Gaussian.Norm.Basic.normSq ((parameter selected input).sample index - 0) ≤ _
  rw [Gaussian.Basic.sub_zero, parameter, GeometricApproximation.mul_sample, Gaussian.Norm.Basic.normSq_mul]
  exact (movement.trans paid).trans_eq quarter

/-- The actual retained phase preserves the original balanced infinity polynomial at the same coherent input.

Coprimality identifies the computed base power with the original sheet
count. The original phase power equation then transports synchronized
polynomial substitution through the actual named multiplication program.
-/
@[expose] def polynomial_invariant (selected : Phase curve) (input : GeometricApproximation) :
    NamedEquivalent
      (Horner.polynomialEval (curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower)
        (CoherentNamed.ofApproximation (parameter selected input).toApproximation)).name
      (Horner.polynomialEval (curve.toCurve.infinityPolynomial curve.toCurve.infinityBasePower)
        (CoherentNamed.ofApproximation input.toApproximation)).name := by
  have unit := selected.geometricEquation
  change NamedEquivalent
    (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation selected.geometric.toApproximation) sheets).name
    (CoherentNamed.Coherence.exact 1).name at unit
  rw [curve.infinityBasePower_eq]
  exact Substitution.unit_phase (Dense.Gaussian.Reciprocal.reversed curve.polynomial) sheets
    selected.geometric input unit

/-- Original unit-root inverse caches agree after the retained unit-phase parameter change.

Both coordinate families remain indexed by the same original infinity
source. Their actual balanced polynomial values agree operationally, and
the shared inverse comparison retains both caches and residual allowances.
-/
@[expose] def unit_value_equivalent (selected : Phase curve) (sheet : Fin sheets) (input : GeometricApproximation)
    {originalInside : ∀ index, (curve.toCurve.infinityInverseCoordinates sheet).box.Contains (input.sample index)}
    {rotatedInside : ∀ index, (curve.toCurve.infinityInverseCoordinates sheet).box.Contains
      ((parameter selected input).sample index)}
    (rotated : (curve.toCurve.infinityInverseCoordinates sheet).Progressive (parameter selected input) rotatedInside)
    (original : (curve.toCurve.infinityInverseCoordinates sheet).Progressive input originalInside) :
    NamedEquivalent
      (Coordinates.Progressive.value rotated).name
      (Coordinates.Progressive.value original).name :=
  Coordinates.Progressive.equivalent_of_parameter_values
    rotated original (polynomial_invariant selected input)

/-- Both original infinity inverse-cache families over a common-domain stream and its retained phase rotation.

This exact pair keeps the complete original source and computed containment
proofs in its indices. Its two components are the original progressive
coordinate families, with no copied owner or alternate root identity.
-/
@[expose] def Coordinates (selected : Phase curve) (sheet : Fin sheets) (input : GeometricApproximation)
    (inside : ∀ index, (box selected sheet).Contains (input.sample index)) : Type 1 :=
  (curve.toCurve.infinityInverseCoordinates sheet).Progressive input
      (fun index => input_inside selected sheet (inside index)) ×
    (curve.toCurve.infinityInverseCoordinates sheet).Progressive (parameter selected input)
      (fun index => parameter_inside selected sheet input index (inside index))

namespace Coordinates

variable {selected : Phase curve} {sheet : Fin sheets} {input : GeometricApproximation}
  {inside : ∀ index, (box selected sheet).Contains (input.sample index)}

/-- Construct both cache families using the original chart and the same computed common-domain certificate. -/
@[expose] def ofInput (selected : Phase curve) (sheet : Fin sheets) (input : GeometricApproximation)
    (inside : ∀ index, (box selected sheet).Contains (input.sample index)) : Coordinates selected sheet input inside :=
  let coordinates := curve.toCurve.infinityInverseCoordinates sheet
  ⟨Coordinates.Progressive.ofInput coordinates input
      (fun index => input_inside selected sheet (inside index)),
    Coordinates.Progressive.ofInput coordinates (parameter selected input)
      (fun index => parameter_inside selected sheet input index (inside index))⟩

/-- Compare both actual unit values using the same retained original and rotated coordinate caches. -/
@[expose] def equivalent (coordinates : Coordinates selected sheet input inside) :
    NamedEquivalent (Coordinates.Progressive.value coordinates.2).name
      (Coordinates.Progressive.value coordinates.1).name :=
  unit_value_equivalent selected sheet input coordinates.2 coordinates.1

/-- One finite comparison of the retained rotated and original unit-root sample programs. -/
@[expose] def Comparison (coordinates : Coordinates selected sheet input inside)
    (leftStart rightStart : Nat) (target : Fraction.Rational) : Type :=
  Equivalence.Comparison
    (Name.Sampling.approximation
      (Coordinates.Progressive.value coordinates.2).name)
    (Name.Sampling.approximation
      (Coordinates.Progressive.value coordinates.1).name)
    leftStart rightStart target

/-- Answer a positive finite request with the same retained pair of infinity inverse-cache families. -/
@[expose] def compare (coordinates : Coordinates selected sheet input inside)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    Comparison coordinates leftStart rightStart target :=
  coordinates.equivalent.compare leftStart rightStart target positive

/-- The actual rotated affine y name equals inverse phase scaling of the same original affine y name.

The original and rotated unit values come from the same retained inverse
source and both actual cache families. Their comparison transports the
numerator; product division then separates the original prepared parameter
and phase, each with its retained apartness certificate.
-/
@[expose] def value_equivalent (coordinates : Coordinates selected sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    NamedEquivalent
      (Infinity.progressiveValue curve.toCurve sheet (parameter selected input)
        (fun index => parameter_inside selected sheet input index (inside index)) coordinates.2
        (parameterPossibleApart selected input apart)).name
      (CoherentNamed.divPower
        (Infinity.progressiveValue curve.toCurve sheet input
          (fun index => input_inside selected sheet (inside index)) coordinates.1 apart)
        selected.value selected.apart curve.toCurve.infinityRootPower).name := by
  exact Infinity.valueSamples_phase curve.toCurve input (parameter selected input)
    coordinates.1.geometric coordinates.2.geometric apart (parameterPossibleApart selected input apart)
    selected.value selected.apart coordinates.equivalent (preparedParameter_equivalent selected input apart)

/-- Both actual affine coordinate comparisons for one retained unit-phase change of infinity parameter.

The x names agree. The rotated y name agrees with repeated inverse phase
scaling of the original y name. Both comparisons retain the same original
and rotated inverse-cache families and parameter preparations.
-/
@[expose] def AffineAgreement (coordinates : Coordinates selected sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    Type :=
  NamedEquivalent
      (Infinity.progressiveBase curve.toCurve (parameter selected input)
        (parameterPossibleApart selected input apart)).name
      (Infinity.progressiveBase curve.toCurve input apart).name ×
    NamedEquivalent
      (Infinity.progressiveValue curve.toCurve sheet (parameter selected input)
        (fun index => parameter_inside selected sheet input index (inside index)) coordinates.2
        (parameterPossibleApart selected input apart)).name
      (CoherentNamed.divPower
        (Infinity.progressiveValue curve.toCurve sheet input
          (fun index => input_inside selected sheet (inside index)) coordinates.1 apart)
        selected.value selected.apart curve.toCurve.infinityRootPower).name

/-- Construct the paired affine readback comparison from the same retained infinity inverse caches. -/
@[expose] def affineAgreement (coordinates : Coordinates selected sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    AffineAgreement coordinates apart :=
  ⟨base_equivalent selected input apart, coordinates.value_equivalent apart⟩

/-- A cubic coprime phase change gives an actual affine y value distinct from the original value.

Both inverse caches retain the same original source. Product division moves
the proposed affine equality to a fixed quotient of that source's original
unit value. Its shared residual preparation permits numerator cancellation;
coprimality and the original cubic phase exclusion rule out the resulting
unit phase power.
-/
theorem value_not_equivalent (cubic : sheets = 3) (coordinates : Coordinates selected sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (preparation : Coordinates.Progressive.ValuePreparation
      (curve.toCurve.infinityInverseCoordinates sheet)) :
    NamedEquivalent
      (Infinity.progressiveValue curve.toCurve sheet (parameter selected input)
        (fun index => parameter_inside selected sheet input index (inside index)) coordinates.2
        (parameterPossibleApart selected input apart)).name
      (Infinity.progressiveValue curve.toCurve sheet input
        (fun index => input_inside selected sheet (inside index)) coordinates.1 apart).name → False := by
  cases cubic
  intro equivalent
  let originalParameter := input.prepared apart
  let rotatedParameter := (parameter selected input).prepared (parameterPossibleApart selected input apart)
  let originalUnit := Coordinates.Progressive.value coordinates.1
  let count := curve.toCurve.infinityRootPower
  let rotatedApart := (parameter selected input).preparedApart (parameterPossibleApart selected input apart)
  have product := preparedParameter_equivalent selected input apart
  have productReversed := product.trans
    (Name.Coherent.Arithmetic.Product.Laws.coherentMul_comm selected.value originalParameter)
  have parameterLast := CoherentNamed.divPower.by_product originalUnit rotatedParameter originalParameter selected.value
    rotatedApart (input.preparedApart apart) selected.apart productReversed count
  have rotated := Infinity.valueSamples_equivalent curve.toCurve (parameter selected input)
    (parameterPossibleApart selected input apart) coordinates.2.geometric
  have original := Infinity.valueSamples_equivalent curve.toCurve input apart coordinates.1.geometric
  have units := CoherentNamed.divPower.respects (Coordinates.Progressive.value coordinates.2) originalUnit
    rotatedParameter rotatedParameter
    rotatedApart rotatedApart coordinates.equivalent (NamedEquivalent.refl _) count
  have quotients := parameterLast.symm.trans (units.symm.trans (rotated.trans (equivalent.trans original.symm)))
  have fixedUnit := CoherentNamed.divPower.numerators_of_equivalent
    (CoherentNamed.divPower originalUnit selected.value selected.apart count) originalUnit originalParameter
    (input.preparedApart apart) count quotients
  have unit := preparation.unit_of_fixed_quotient coordinates.1 selected.value selected.apart count fixedUnit
  have remainder : count % 3 ≠ 0 := by
    change curve.toCurve.infinityRootPower % 3 ≠ 0
    rw [curve.infinityRootPower_eq]
    intro zero
    cases curve.degree_residue with
    | inl first => exact (by decide : (1 : Nat) ≠ 0) (first.symm.trans zero)
    | inr second => exact (by decide : (2 : Nat) ≠ 0) (second.symm.trans zero)
  exact selected.power_not_equivalent_one rfl count remainder unit

/-- The original affine value scaled by the retained phase according to its displayed finite orbit index. -/
@[expose] def phaseValue (coordinates : Coordinates selected sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (index : Fin sheets) : CoherentNamed :=
  CoherentNamed.divPower
    (Infinity.progressiveValue curve.toCurve sheet input
      (fun position => input_inside selected sheet (inside position)) coordinates.1 apart)
    selected.value selected.apart (index.val * curve.toCurve.infinityRootPower)

/-- The actual rotated affine y reading agrees with the same original finite phase orbit's first successor. -/
@[expose] def phaseValue_rotated (coordinates : Coordinates selected sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    NamedEquivalent
      (Infinity.progressiveValue curve.toCurve sheet (parameter selected input)
        (fun index => parameter_inside selected sheet input index (inside index)) coordinates.2
        (parameterPossibleApart selected input apart)).name
      (coordinates.phaseValue apart
        ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) curve.toCurve.sheetsAtLeastTwo⟩).name := by
  dsimp only [phaseValue]
  rw [Nat.one_mul]
  exact coordinates.value_equivalent apart

/-- Every retained finite phase-orbit y value satisfies the original affine equation at the same actual x program.

The phase's original sheet-count power is operationally one. Raising the
actual repeated phase quotient multiplies its count by the sheet count;
that unit-period factor cancels, leaving the same original affine y power
and its retained coherent-parameter curve equation.
-/
@[expose] def phaseValue_equation (coordinates : Coordinates selected sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (index : Fin sheets) :
    NamedEquivalent (Name.Coherent.Power.positivePower (coordinates.phaseValue apart index) (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial (Infinity.progressiveBase curve.toCurve input apart)).name := by
  let original := Infinity.progressiveValue curve.toCurve sheet input
    (fun position => input_inside selected sheet (inside position)) coordinates.1 apart
  let count := index.val * curve.toCurve.infinityRootPower
  have unit := selected.namedEquation
  change NamedEquivalent (Name.Coherent.Power.namedPower selected.value sheets).name
    (CoherentNamed.Coherence.exact 1).name at unit
  have multiple := Name.Coherent.Power.namedPower_unit_multiple selected.value sheets unit count
  rw [Nat.mul_comm sheets count] at multiple
  have quotientPower := CoherentNamed.divPower.power_equivalent original selected.value selected.apart count sheets
  have cancel := CoherentNamed.divPower.by_unit_power (Name.Coherent.Power.namedPower original sheets)
    selected.value selected.apart (count * sheets) multiple
  have phasePower := Name.Coherent.Power.positivePower_equivalent_namedPower
    (coordinates.phaseValue apart index) (sheets - 1)
  have originalPower := Name.Coherent.Power.positivePower_equivalent_namedPower original (sheets - 1)
  have positive : 1 ≤ sheets := (show 1 ≤ 2 by decide).trans curve.toCurve.sheetsAtLeastTwo
  rw [Nat.sub_add_cancel positive] at phasePower originalPower
  exact phasePower.trans (quotientPower.trans (cancel.trans
    (originalPower.symm.trans (Infinity.progressiveEquation curve.toCurve sheet input
      (fun position => input_inside selected sheet (inside position)) coordinates.1 apart))))

/-- Every displayed cubic orbit index is exactly zero, one or two. -/
private theorem cubic_index_cases (index : Fin 3) : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 := by
  by_cases zero : index.val = 0
  · exact Or.inl zero
  by_cases one : index.val = 1
  · exact Or.inr (Or.inl one)
  have two : index.val = 2 := by
    have bound := index.isLt
    omega0
  exact Or.inr (Or.inr two)

/-- The three cubic phase-orbit values are pairwise operationally distinct for the original coprime curve.

The actual first phase step is nontrivial by the retained unit-source
comparison. Cubic quotient periodicity rules out equality with the second
step. Finite index cases consume those same named quotient programs and
the original phase's apartness, without constructing new root occurrences.
-/
theorem phaseValue_distinct (cubic : sheets = 3) (coordinates : Coordinates selected sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (preparation : Coordinates.Progressive.ValuePreparation
      (curve.toCurve.infinityInverseCoordinates sheet))
    (first second : Fin sheets) (different : first ≠ second) :
    NamedEquivalent (coordinates.phaseValue apart first).name (coordinates.phaseValue apart second).name → False := by
  cases cubic
  intro equivalent
  let original := Infinity.progressiveValue curve.toCurve sheet input
    (fun index => input_inside selected sheet (inside index)) coordinates.1 apart
  let step := curve.toCurve.infinityRootPower
  have nontrivial : NamedEquivalent (CoherentNamed.divPower original selected.value selected.apart step).name
      original.name → False := by
    intro fixed
    exact coordinates.value_not_equivalent rfl apart preparation
      ((coordinates.value_equivalent apart).trans fixed)
  have cube := selected.namedEquation
  change NamedEquivalent (Name.Coherent.Power.namedPower selected.value 3).name
    (CoherentNamed.Coherence.exact 1).name at cube
  have pair := CoherentNamed.divPower.cubic_iterates_distinct original selected.value selected.apart
    step cube nontrivial
  have firstCases := cubic_index_cases first
  have secondCases := cubic_index_cases second
  have unequal : first.val ≠ second.val := fun equal => different (Fin.ext equal)
  change NamedEquivalent (CoherentNamed.divPower original selected.value selected.apart (first.val * step)).name
    (CoherentNamed.divPower original selected.value selected.apart (second.val * step)).name at equivalent
  rcases firstCases with zero | one | two
  · rcases secondCases with otherZero | otherOne | otherTwo
    · exact unequal (zero.trans otherZero.symm)
    · rw [zero, otherOne, Nat.zero_mul, Nat.one_mul] at equivalent
      exact nontrivial equivalent.symm
    · rw [zero, otherTwo, Nat.zero_mul] at equivalent
      exact pair.1 equivalent.symm
  · rcases secondCases with otherZero | otherOne | otherTwo
    · rw [one, otherZero, Nat.one_mul, Nat.zero_mul] at equivalent
      exact nontrivial equivalent
    · exact unequal (one.trans otherOne.symm)
    · rw [one, otherTwo, Nat.one_mul] at equivalent
      exact pair.2 equivalent.symm
  · rcases secondCases with otherZero | otherOne | otherTwo
    · rw [two, otherZero, Nat.zero_mul] at equivalent
      exact pair.1 equivalent
    · rw [two, otherOne, Nat.one_mul] at equivalent
      exact pair.2 equivalent
    · exact unequal (two.trans otherTwo.symm)

end Coordinates

end Purelib.Curves.Superelliptic.Charts.Infinity.Deck
