module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Deck.Orbit
import Purelib.Curves.Superelliptic.Charts.Infinity.Deck.Orbit.PhaseOwners
public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Preparation
public import Purelib.Curves.Superelliptic.Sheets.Owners
import Purelib.Data.Fin.Cyclic.Bijection

/-!
# Original affine fibre owners of reconstructed infinity readings

A nonzero exact parameter reconstructs one original unramified affine base
point. Every actual phase-power coordinate cache satisfies that same curve
equation. Fixed original sheet selection identifies the retained readings
with the curve's complete original fibre family.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Deck.Orbit

open Purelib
open Purelib.Data
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

variable {sheets : Nat} {curve : CoprimeCurve sheets} {selected : Phase curve} {sheet : Fin sheets}

namespace Coordinates

/-- Distinct powers from the saved unit loop give distinct original affine values at every coprime sheet count.

The same inverse-coordinate tail supplies an apart numerator. Clearing its
two actual rotated-parameter quotients and cancelling the common original
parameter power identifies their phase powers at the polynomial degree.
The original Bézout certificate and unit equations then identify the phase
names, contradicting their saved complete-isolation owner indices.
-/
theorem values_distinct_of_loop
    (actual : Progressive.Power.Unit.Circuit.Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners actual.phase.phase.selected) {input : GeometricApproximation}
    {inside : ∀ position, (box actual.phase.phase.selected sheet).Contains (input.sample position)}
    (coordinates : Coordinates actual.phase.phase.selected sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (first last : Fin sheets) (different : first ≠ last) :
    NamedEquivalent (coordinates.value apart first).name (coordinates.value apart last).name → False := by
  intro same
  let selected := actual.phase.phase.selected
  let preparation := Power.Track.Neighborhood.Coordinates.Progressive.ValuePreparation.ofCoordinates
    (curve.toCurve.infinityInverseCoordinates sheet)
  let numerator := preparation.value coordinates.1.1
  let original := input.prepared apart
  let firstParameter := (parameter selected first.val input).prepared
    (parameterPossibleApart selected first.val input apart)
  let lastParameter := (parameter selected last.val input).prepared
    (parameterPossibleApart selected last.val input apart)
  let firstApart := (parameter selected first.val input).preparedApart
    (parameterPossibleApart selected first.val input apart)
  let lastApart := (parameter selected last.val input).preparedApart
    (parameterPossibleApart selected last.val input apart)
  let count := curve.toCurve.infinityRootPower
  have firstQuotient := CoherentNamed.divPower.respects
    (Power.Track.Neighborhood.Coordinates.Progressive.value (coordinates.2 first)) numerator
    firstParameter firstParameter firstApart firstApart
    ((coordinates.unit_equivalent first).trans (preparation.equivalent coordinates.1.1))
    (NamedEquivalent.refl _) count
  have lastQuotient := CoherentNamed.divPower.respects
    (Power.Track.Neighborhood.Coordinates.Progressive.value (coordinates.2 last)) numerator
    lastParameter lastParameter lastApart lastApart
    ((coordinates.unit_equivalent last).trans (preparation.equivalent coordinates.1.1))
    (NamedEquivalent.refl _) count
  have firstSamples := Infinity.valueSamples_equivalent curve.toCurve (parameter selected first.val input)
    (parameterPossibleApart selected first.val input apart) (coordinates.2 first).geometric
  have lastSamples := Infinity.valueSamples_equivalent curve.toCurve (parameter selected last.val input)
    (parameterPossibleApart selected last.val input apart) (coordinates.2 last).geometric
  have denominatorReadings := firstSamples.trans (same.trans lastSamples.symm)
  have denominators := CoherentNamed.divPower.denominators_of_equivalent
    numerator numerator firstParameter lastParameter (preparation.apart coordinates.1.1)
    firstApart lastApart count (NamedEquivalent.refl _)
    (firstQuotient.symm.trans (denominatorReadings.trans lastQuotient))
  have firstProduct := (Name.Coherent.Power.namedPower_respects firstParameter
    (CoherentNamed.mul (phaseValue selected first.val) original)
    (preparedParameter_equivalent selected first.val input apart) count).trans
      (Name.Coherent.Power.namedPower_mul (phaseValue selected first.val) original count)
  have lastProduct := (Name.Coherent.Power.namedPower_respects lastParameter
    (CoherentNamed.mul (phaseValue selected last.val) original)
    (preparedParameter_equivalent selected last.val input apart) count).trans
      (Name.Coherent.Power.namedPower_mul (phaseValue selected last.val) original count)
  have powers := Division.Cancellation.coherentMul_cancel_namedPower_right original
    (Name.Coherent.Power.namedPower (phaseValue selected first.val) count)
    (Name.Coherent.Power.namedPower (phaseValue selected last.val) count)
    (input.preparedApart apart) count (firstProduct.symm.trans (denominators.trans lastProduct))
  have count_eq : count = curve.polynomial.natDegree := curve.infinityRootPower_eq
  have phaseNames := Name.Coherent.Power.namedPower_eq_of_coprime
    (phaseValue selected first.val) (phaseValue selected last.val) (phaseApart selected last.val) curve.coprime
    ((phase_unit selected first.val).trans (phase_unit selected last.val).symm)
    (powers.transport
      (congrArg (fun exponent => (Name.Coherent.Power.namedPower (phaseValue selected first.val) exponent).name)
        count_eq)
      (congrArg (fun exponent => (Name.Coherent.Power.namedPower (phaseValue selected last.val) exponent).name)
        count_eq))
  exact PhaseOwners.phase_values_distinct_of_loop actual bank first last different phaseNames

/-- The original unrotated affine y program retained by the complete phase coordinate bank. -/
@[expose] def referenceValue {input : GeometricApproximation}
    {inside : ∀ index, (box selected sheet).Contains (input.sample index)}
    (coordinates : Coordinates selected sheet input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process) :
    CoherentNamed :=
  Infinity.progressiveValue curve.toCurve sheet input
    (fun index => Deck.input_inside selected sheet ((refines_step selected sheet).contains (inside index)))
    coordinates.1.1 apart

/-- The exact-parameter view of the same original phase-power coordinate bank on its retained common square. -/
@[expose] def AtPoint (selected : Phase curve) (sheet : Fin sheets) (point : Gaussian.Basic.Canonical)
    (inside : (box selected sheet).Contains point) : Type 1 :=
  Coordinates selected sheet (GeometricApproximation.exact point) (fun _ => inside)

/-- Construct the original phase-power coordinate bank at the same retained exact parameter. -/
def AtPoint.ofParameter (selected : Phase curve) (sheet : Fin sheets) (point : Gaussian.Basic.Canonical)
    (inside : (box selected sheet).Contains point) : AtPoint selected sheet point inside :=
  Coordinates.ofInput selected sheet (GeometricApproximation.exact point) (fun _ => inside)

variable {point : Gaussian.Basic.Canonical} {inside : (box selected sheet).Contains point}

/-- Every reconstructed phase reading at a nonzero parameter satisfies the same original exact affine fibre equation.

The same prepared constant parameter recovers its original inverse-power
base coordinate. Horner transport carries each retained curve equation to
evaluation at that exact affine base point, preserving the original cache
bank and its actual phase-power y program.
-/
def AtPoint.equation (coordinates : AtPoint selected sheet point inside) (nonzero : point ≠ 0) (index : Fin sheets) :
    NamedEquivalent
      (Name.Coherent.Power.positivePower
        (coordinates.value (GeometricApproximation.exactPossibleApart point nonzero) index) (sheets - 1)).name
      (CoherentNamed.Coherence.exact
        (curve.polynomial.eval (point ^ curve.toCurve.infinityBasePower)⁻¹)).name := by
  let apart := GeometricApproximation.exactPossibleApart point nonzero
  have baseSame := Infinity.progressiveBase_exact curve.toCurve point apart
  have evaluated := Horner.horner_respects
    (Infinity.progressiveBase curve.toCurve (GeometricApproximation.exact point) apart)
    (Infinity.base curve.toCurve point) (CoherentNamed.Coherence.exact 0) (CoherentNamed.Coherence.exact 0)
    baseSame (NamedEquivalent.refl _) curve.polynomial.coeffs
  exact (Coordinates.equation coordinates apart index).trans
    (evaluated.trans (Horner.polynomialEval_exact curve.polynomial (point ^ curve.toCurve.infinityBasePower)⁻¹))

/-- The reconstructed exact affine base has a nonzero original defining polynomial. -/
theorem AtPoint.fibreNonzero (_coordinates : AtPoint selected sheet point inside) (nonzero : point ≠ 0) :
    curve.polynomial.eval (point ^ curve.toCurve.infinityBasePower)⁻¹ ≠ 0 :=
  Infinity.affine_parameter_nonzero curve.toCurve sheet point (input_inside selected sheet inside) nonzero

/-- Select original curve fibre owners of every actual reconstructed reading at the same retained exact parameter.

The affine polynomial's nonzero witness is computed from the original
coordinate region. Every original reading's curve equation is retained;
one complete original affine-fibre preparation supplies their fixed owner
selections and whole-program comparisons.
-/
def AtPoint.fibreOwners (coordinates : AtPoint selected sheet point inside) (nonzero : point ≠ 0) :
    curve.toCurve.FibreOwners (point ^ curve.toCurve.infinityBasePower)⁻¹ (coordinates.fibreNonzero nonzero)
      (fun index => coordinates.value (GeometricApproximation.exactPossibleApart point nonzero) index) :=
  Curve.FibreOwners.ofReadings curve.toCurve (point ^ curve.toCurve.infinityBasePower)⁻¹
    (coordinates.fibreNonzero nonzero)
    (fun index => coordinates.value (GeometricApproximation.exactPossibleApart point nonzero) index)
    (coordinates.equation nonzero)

/-- In the cubic coprime case the actual reconstructed infinity readings cover the complete original affine fibre.

Their original cache bank supplies pairwise distinction without an extra
caller certificate. Fixed original sheet comparison and bounded preimage
search return the complete actual owner matching above the same exact
reconstructed affine base point.
-/
def AtPoint.fibreMatching (coordinates : AtPoint selected sheet point inside) (cubic : sheets = 3)
    (nonzero : point ≠ 0) : Fin.Bijection sheets sheets :=
  (coordinates.fibreOwners nonzero).matching
    (coordinates.values_distinct cubic (GeometricApproximation.exactPossibleApart point nonzero))

/-- The exact original affine-fibre owner bank indexed by these retained infinity readings.

This reducible view preserves the original curve, exact base point,
nonzero certificate and actual cache-bank readings. The original owner
constructor supplies it without rebuilding or copying any sheet identity.
-/
@[expose] def AtPoint.FibreOwners (coordinates : AtPoint selected sheet point inside) (nonzero : point ≠ 0) : Type :=
  curve.toCurve.FibreOwners (point ^ curve.toCurve.infinityBasePower)⁻¹ (coordinates.fibreNonzero nonzero)
    (fun index => coordinates.value (GeometricApproximation.exactPossibleApart point nonzero) index)

/-- Advance the actual original affine sheet owners through one retained infinity phase step.

The same complete affine-fibre matching transports finite successor to
the original curve sheet indices. Both directions retain that matching;
no new fibre family or independent permutation table is introduced.
-/
def AtPoint.phasePermutation (coordinates : AtPoint selected sheet point inside) (cubic : sheets = 3)
    (nonzero : point ≠ 0) (owners : coordinates.FibreOwners nonzero) : Fin.Bijection sheets sheets :=
  let matching := owners.matching
    (coordinates.values_distinct cubic (GeometricApproximation.exactPossibleApart point nonzero))
  matching.conjugate (Fin.Cyclic.Successor.bijection (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo))

/-- Advance the actual affine owners using the same saved unit loop at every coprime sheet count.

The original owner matching and cyclic successor algorithms retain their
ordered finite maps. The saved loop's complete-isolation index law proves
that those same affine readings are distinct, including composite counts.
-/
def AtPoint.phasePermutation_of_loop
    (actual : Progressive.Power.Unit.Circuit.Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners actual.phase.phase.selected)
    {inside : (box actual.phase.phase.selected sheet).Contains point}
    (coordinates : AtPoint actual.phase.phase.selected sheet point inside)
    (nonzero : point ≠ 0) (owners : coordinates.FibreOwners nonzero) : Fin.Bijection sheets sheets :=
  let matching := owners.matching
    (coordinates.values_distinct_of_loop actual bank (GeometricApproximation.exactPossibleApart point nonzero))
  matching.conjugate (Fin.Cyclic.Successor.bijection (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo))

/-- The saved-loop affine phase action advances the same selected original owner to its cyclic successor. -/
theorem AtPoint.phasePermutation_of_loop_forward
    (actual : Progressive.Power.Unit.Circuit.Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners actual.phase.phase.selected)
    {inside : (box actual.phase.phase.selected sheet).Contains point}
    (coordinates : AtPoint actual.phase.phase.selected sheet point inside)
    (nonzero : point ≠ 0) (owners : coordinates.FibreOwners nonzero) (index : Fin sheets) :
    (coordinates.phasePermutation_of_loop actual bank nonzero owners).forward (owners.index index) =
      owners.index (Fin.Cyclic.Successor.cyclicSuccessor
        (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo) index) := by
  let distinct := coordinates.values_distinct_of_loop actual bank
    (GeometricApproximation.exactPossibleApart point nonzero)
  let matching := owners.matching distinct
  let next := Fin.Cyclic.Successor.cyclicSuccessor
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo) index
  have original := Fin.Bijection.conjugate_forward matching
    (Fin.Cyclic.Successor.bijection (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo)) index
  change (matching.conjugate
    (Fin.Cyclic.Successor.bijection (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo))).forward
      ((owners.matching distinct).forward index) = (owners.matching distinct).forward next at original
  rw [owners.matching_forward distinct index, owners.matching_forward distinct next] at original
  exact original

/-- The actual cubic phase action connects the complete original affine fibre in one finite cycle. -/
theorem AtPoint.phasePermutation_isSingleCycle (coordinates : AtPoint selected sheet point inside)
    (cubic : sheets = 3) (nonzero : point ≠ 0) (owners : coordinates.FibreOwners nonzero) :
    Fin.Bijection.IsSingleCycle (coordinates.phasePermutation cubic nonzero owners) :=
  Fin.Bijection.IsSingleCycle.conjugate
    (owners.matching (coordinates.values_distinct cubic (GeometricApproximation.exactPossibleApart point nonzero)))
    (Fin.Cyclic.Successor.bijection_isSingleCycle (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo))

/-- The actual affine phase action sends each original selected owner to its same next phase owner. -/
theorem AtPoint.phasePermutation_forward (coordinates : AtPoint selected sheet point inside)
    (cubic : sheets = 3) (nonzero : point ≠ 0) (owners : coordinates.FibreOwners nonzero) (index : Fin sheets) :
    (coordinates.phasePermutation cubic nonzero owners).forward (owners.index index) =
      owners.index (Fin.Cyclic.Successor.cyclicSuccessor
        (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo) index) := by
  let distinct := coordinates.values_distinct cubic (GeometricApproximation.exactPossibleApart point nonzero)
  let matching := owners.matching distinct
  let next := Fin.Cyclic.Successor.cyclicSuccessor
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo) index
  have original := Fin.Bijection.conjugate_forward matching
    (Fin.Cyclic.Successor.bijection (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo)) index
  change (matching.conjugate
    (Fin.Cyclic.Successor.bijection (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo))).forward
      ((owners.matching distinct).forward index) = (owners.matching distinct).forward next at original
  rw [owners.matching_forward distinct index, owners.matching_forward distinct next] at original
  exact original

/-- A transported original sheet reads the actual next phase quotient from the retained infinity coordinate bank.

The exact affine base, original selected sheet index and actual reconstructed
reading remain fixed. The owner matching's successor law and whole-program
sheet comparison identify the transported original sheet with repeated
division of that same actual reading by the original retained phase.
-/
def AtPoint.phasePermutation_reading (coordinates : AtPoint selected sheet point inside)
    (cubic : sheets = 3) (nonzero : point ≠ 0) (owners : coordinates.FibreOwners nonzero) (index : Fin sheets) :
    NamedEquivalent
      (curve.toCurve.sheetValues (point ^ curve.toCurve.infinityBasePower)⁻¹ (coordinates.fibreNonzero nonzero)
        ((coordinates.phasePermutation cubic nonzero owners).forward (owners.index index))).value.name
      (CoherentNamed.divPower
        (coordinates.value (GeometricApproximation.exactPossibleApart point nonzero) index)
        selected.value selected.apart curve.toCurve.infinityRootPower).name := by
  let apart := GeometricApproximation.exactPossibleApart point nonzero
  let next := Fin.Cyclic.Successor.cyclicSuccessor (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo) index
  have indices := coordinates.phasePermutation_forward cubic nonzero owners index
  rw [indices]
  exact (owners.sheetEquivalent next).symm.trans (coordinates.value_successor apart index)

/-- Equivalent coherent parameter programs retain the same exact original affine fibre owners.

The supplied exact parameter remains in the original common chart square.
The actual coherent input keeps its own inverse caches and division
preparation. Base comparison transports its original curve equations to
the exact fibre, and one shared original isolation selects its actual values.
-/
def fibreOwnersAtPoint {input : GeometricApproximation}
    {inputInside : ∀ position, (box selected sheet).Contains (input.sample position)}
    (coordinates : Coordinates selected sheet input inputInside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (point : Gaussian.Basic.Canonical) (inside : (box selected sheet).Contains point) (nonzero : point ≠ 0)
    (parameters : Equivalent input.toApproximation (GeometricApproximation.exact point).toApproximation) :
    curve.toCurve.FibreOwners (point ^ curve.toCurve.infinityBasePower)⁻¹
      (Infinity.affine_parameter_nonzero curve.toCurve sheet point (input_inside selected sheet inside) nonzero)
      (fun index => coordinates.value apart index) := by
  let exactApart := GeometricApproximation.exactPossibleApart point nonzero
  have baseSame := (Infinity.progressiveBase_respects curve.toCurve input
    (GeometricApproximation.exact point) apart exactApart parameters).trans
      (Infinity.progressiveBase_exact curve.toCurve point exactApart)
  have evaluated := Horner.horner_respects (Infinity.progressiveBase curve.toCurve input apart)
    (Infinity.base curve.toCurve point) (CoherentNamed.Coherence.exact 0) (CoherentNamed.Coherence.exact 0)
    baseSame (NamedEquivalent.refl _) curve.polynomial.coeffs
  exact Curve.FibreOwners.ofReadings curve.toCurve (point ^ curve.toCurve.infinityBasePower)⁻¹
    (Infinity.affine_parameter_nonzero curve.toCurve sheet point (input_inside selected sheet inside) nonzero)
    (fun index => coordinates.value apart index)
    (fun index => (coordinates.equation apart index).trans
      (evaluated.trans (Horner.polynomialEval_exact curve.polynomial (point ^ curve.toCurve.infinityBasePower)⁻¹)))

/-- Coherent parameter refinements of a nonzero exact point cover the same complete original cubic affine fibre.

Actual cache-bank distinction supplies injectivity without a caller's
ownership evidence. The matching retains the coherent input's actual
readings and the original exact fibre's complete sheet family.
-/
def fibreMatchingAtPoint {input : GeometricApproximation}
    {inputInside : ∀ position, (box selected sheet).Contains (input.sample position)}
    (coordinates : Coordinates selected sheet input inputInside) (cubic : sheets = 3)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (point : Gaussian.Basic.Canonical) (inside : (box selected sheet).Contains point) (nonzero : point ≠ 0)
    (parameters : Equivalent input.toApproximation (GeometricApproximation.exact point).toApproximation) :
    Fin.Bijection sheets sheets :=
  (coordinates.fibreOwnersAtPoint apart point inside nonzero parameters).matching
    (coordinates.values_distinct cubic apart)

/-- Equivalent coherent refinements retain identical original sheet indices at their common exact parameter.

The two banks keep their own actual input programs, division preparations
and fixed-owner localizations. Operational comparison of every actual
phase-power reading and original sheet separation identify their owner
indices, so independently prepared refinements preserve the sheet matching.
-/
theorem fibreOwnersAtPoint_index_eq {firstInput secondInput : GeometricApproximation}
    {firstInside : ∀ position, (box selected sheet).Contains (firstInput.sample position)}
    {secondInside : ∀ position, (box selected sheet).Contains (secondInput.sample position)}
    (first : Coordinates selected sheet firstInput firstInside)
    (second : Coordinates selected sheet secondInput secondInside)
    (firstApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation firstInput.toApproximation).name.process)
    (secondApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation secondInput.toApproximation).name.process)
    (point : Gaussian.Basic.Canonical) (inside : (box selected sheet).Contains point) (nonzero : point ≠ 0)
    (firstParameters : Equivalent firstInput.toApproximation (GeometricApproximation.exact point).toApproximation)
    (secondParameters : Equivalent secondInput.toApproximation (GeometricApproximation.exact point).toApproximation)
    (index : Fin sheets) :
    (first.fibreOwnersAtPoint firstApart point inside nonzero firstParameters).index index =
      (second.fibreOwnersAtPoint secondApart point inside nonzero secondParameters).index index :=
  Curve.FibreOwners.index_eq_of_equivalent
    (first.fibreOwnersAtPoint firstApart point inside nonzero firstParameters)
    (second.fibreOwnersAtPoint secondApart point inside nonzero secondParameters) index index
    (first.value_respects second firstApart secondApart
      (Equivalent.trans firstParameters (Equivalent.symm secondParameters)) index)

end Coordinates

end Purelib.Curves.Superelliptic.Charts.Infinity.Deck.Orbit
