module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Deck.Fibres
public import Purelib.Curves.Superelliptic.Charts.Infinity.Deck.Orbit.PhaseOwners
public import Purelib.Curves.Superelliptic.Topology.Cells
public import Purelib.Data.Fin.Bijection.OrbitLabeling
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Preparation

/-!
# Original owner correspondence at the infinity vertex link

The retained circuit identity labels the original infinity link by its
actual forward orbit. Its inverse-degree unit readings compare to the
same retained phase quotients. The reconstructed affine fibre uses those
same quotients scaled by the original unrotated y program. Their complete
owner matching intertwines the actual phase action and original vertex link.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Attachment

open Purelib
open Purelib.Data
open Purelib.RootIsolation
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Cyclic
open Purelib.Curves.Superelliptic.Charts.Infinity.Deck.Orbit

variable {sheets : Nat} {curve : CoprimeCurve sheets}

/-- Label the original infinity vertex link by forward orbit from its same retained circuit identity owner.

The reverse-link inverse-orbit labelling retains the original vertex-link
maps and their cycle certificate. Bounded finite preimage search supplies
the inverse labelling without replacing the original owner indices.
-/
@[expose] def unitLabels (prepared : Power.Unit.Circuit.Phase curve.rootDegree curve.sheetsAtLeastTwo) :
    Bijection sheets sheets :=
  OrbitLabeling.inverseOrbitLabeling curve.infinityLink.reverse
    (Cycle.IsSingleCycle.reverse curve.infinityLink_isSingleCycle) prepared.1.index

/-- Every labelled unit owner is the original identity transported by the reverse circuit degree power. -/
theorem unitLabels_forward (prepared : Power.Unit.Circuit.Phase curve.rootDegree curve.sheetsAtLeastTwo)
    (index : Fin sheets) :
    (unitLabels prepared).forward index =
      (power curve.toCurve.powerMonodromy.reverse (curve.polynomial.natDegree * index.val)).forward
        prepared.1.index := by
  have orbit := OrbitLabeling.inverseOrbitLabeling_forward curve.infinityLink.reverse
    (Cycle.IsSingleCycle.reverse curve.infinityLink_isSingleCycle) prepared.1.index index
  have same : Same curve.infinityLink (power curve.toCurve.powerMonodromy.reverse curve.polynomial.natDegree) :=
    curve.infinityLink_forward
  exact orbit.trans
    ((Iteration.iterateForward_same (reverse_reverse curve.infinityLink) index.val prepared.1.index).trans
      ((Iteration.iterateForward_same same index.val prepared.1.index).trans
        ((iterateForward_power curve.toCurve.powerMonodromy.reverse curve.polynomial.natDegree index.val
          prepared.1.index).trans (power_forward _ _ _).symm)))

/-- Each turn of the original infinity link advances its retained orbit label, including the final wrap. -/
theorem unitLabels_successor (prepared : Power.Unit.Circuit.Phase curve.rootDegree curve.sheetsAtLeastTwo)
    (index : Fin sheets) :
    curve.infinityLink.forward ((unitLabels prepared).forward index) =
      (unitLabels prepared).forward
        (Successor.cyclicSuccessor (Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo) index) := by
  let positive := Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo
  have backward := OrbitLabeling.forward_inverseOrbitLabeling positive curve.infinityLink.reverse
    (Cycle.IsSingleCycle.reverse curve.infinityLink_isSingleCycle) prepared.1.index
    (Successor.cyclicSuccessor positive index)
  rw [Successor.predecessor_successor] at backward
  change curve.infinityLink.backward
    ((unitLabels prepared).forward (Successor.cyclicSuccessor positive index)) =
      (unitLabels prepared).forward index at backward
  have forward := congrArg curve.infinityLink.forward backward
  rw [forward_backward] at forward
  exact forward.symm

/-- The actual original unit reading at each infinity-link label is the same retained inverse-degree phase quotient. -/
def unitLabels_reading (prepared : Power.Unit.Circuit.Phase curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners prepared.selected) (cubic : sheets = 3) (index : Fin sheets) :
    NamedEquivalent (bank.reading ((unitLabels prepared).forward index)).name
      (CoherentNamed.divPower (CoherentNamed.Coherence.exact 1) prepared.selected.value prepared.selected.apart
        (curve.polynomial.natDegree * index.val)).name := by
  rw [unitLabels_forward]
  exact (bank.reading_reverse_power prepared cubic _ prepared.1.index).trans
    (CoherentNamed.divPower.respects (bank.reading prepared.1.index) (CoherentNamed.Coherence.exact 1)
      prepared.selected.value prepared.selected.value prepared.selected.apart prepared.selected.apart
      (bank.reading_identity prepared) (NamedEquivalent.refl _) _)

/-- The saved positive loop supplies every original infinity-link phase quotient at all sheet counts.

The original orbit labelling and affine quotient algorithms are unchanged.
Their unit readings use the actual retained loop's reverse-power comparison,
including its saved first endpoint and every original stationary join.
-/
def unitLabels_reading_of_loop
    (actual : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners actual.phase.phase.selected) (index : Fin sheets) :
    NamedEquivalent (bank.reading ((unitLabels actual.phase.phase).forward index)).name
      (CoherentNamed.divPower (CoherentNamed.Coherence.exact 1)
        actual.phase.phase.selected.value actual.phase.phase.selected.apart
        (curve.polynomial.natDegree * index.val)).name := by
  rw [unitLabels_forward]
  exact (bank.reading_reverse_power_of_loop actual _ actual.phase.phase.1.index).trans
    (CoherentNamed.divPower.respects (bank.reading actual.phase.phase.1.index) (CoherentNamed.Coherence.exact 1)
      actual.phase.phase.selected.value actual.phase.phase.selected.value
      actual.phase.phase.selected.apart actual.phase.phase.selected.apart
      (bank.reading_identity actual.phase.phase) (NamedEquivalent.refl _) _)

/-- Match original unit-root labels to the complete original affine fibre through the actual infinity phase readings.

The same retained affine-owner matching follows the original infinity-link
orbit labelling in reverse. Both maps preserve their complete original
families and use those same two bounded inverses.
-/
def ownerMatching (prepared : Power.Unit.Circuit.Phase curve.rootDegree curve.sheetsAtLeastTwo)
    {sheet : Fin sheets} {point : Gaussian.Basic.Canonical}
    {inside : (Deck.Orbit.box prepared.selected sheet).Contains point}
    (coordinates : Coordinates.AtPoint prepared.selected sheet point inside) (cubic : sheets = 3)
    (nonzero : point ≠ 0) (owners : coordinates.FibreOwners nonzero) : Bijection sheets sheets :=
  (owners.matching (coordinates.values_distinct cubic (GeometricApproximation.exactPossibleApart point nonzero))).comp
    (unitLabels prepared).reverse

/-- The retained correspondence sends each original infinity-link label to its actual affine phase owner. -/
theorem ownerMatching_label (prepared : Power.Unit.Circuit.Phase curve.rootDegree curve.sheetsAtLeastTwo)
    {sheet : Fin sheets} {point : Gaussian.Basic.Canonical}
    {inside : (Deck.Orbit.box prepared.selected sheet).Contains point}
    (coordinates : Coordinates.AtPoint prepared.selected sheet point inside) (cubic : sheets = 3)
    (nonzero : point ≠ 0) (owners : coordinates.FibreOwners nonzero) (index : Fin sheets) :
    (ownerMatching prepared coordinates cubic nonzero owners).forward ((unitLabels prepared).forward index) =
      owners.index index := by
  let distinct := coordinates.values_distinct cubic (GeometricApproximation.exactPossibleApart point nonzero)
  change (owners.matching distinct).forward ((unitLabels prepared).backward ((unitLabels prepared).forward index)) = _
  rw [backward_forward]
  exact owners.matching_forward distinct index

/-- One original infinity-link turn transports the same actual affine owner to its next retained parameter phase. -/
theorem ownerMatching_link (prepared : Power.Unit.Circuit.Phase curve.rootDegree curve.sheetsAtLeastTwo)
    {sheet : Fin sheets} {point : Gaussian.Basic.Canonical}
    {inside : (Deck.Orbit.box prepared.selected sheet).Contains point}
    (coordinates : Coordinates.AtPoint prepared.selected sheet point inside) (cubic : sheets = 3)
    (nonzero : point ≠ 0) (owners : coordinates.FibreOwners nonzero) (index : Fin sheets) :
    (ownerMatching prepared coordinates cubic nonzero owners).forward
      (curve.infinityLink.forward ((unitLabels prepared).forward index)) =
    (coordinates.phasePermutation cubic nonzero owners).forward
      ((ownerMatching prepared coordinates cubic nonzero owners).forward ((unitLabels prepared).forward index)) := by
  rw [unitLabels_successor, ownerMatching_label, ownerMatching_label]
  exact (coordinates.phasePermutation_forward cubic nonzero owners index).symm

/-- Match the original unit and affine owners using the same retained positive loop at every coprime sheet count.

The original affine-owner matching follows the original infinity-link
labelling in reverse. Distinctness is derived from this actual saved loop's
phase-power owners rather than from an arbitrary nonidentity phase.
-/
def ownerMatching_of_loop (actual : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners actual.phase.phase.selected) {sheet : Fin sheets} {point : Gaussian.Basic.Canonical}
    {inside : (Deck.Orbit.box actual.phase.phase.selected sheet).Contains point}
    (coordinates : Coordinates.AtPoint actual.phase.phase.selected sheet point inside)
    (nonzero : point ≠ 0) (owners : coordinates.FibreOwners nonzero) : Bijection sheets sheets :=
  (owners.matching (coordinates.values_distinct_of_loop actual bank
    (GeometricApproximation.exactPossibleApart point nonzero))).comp (unitLabels actual.phase.phase).reverse

/-- Saved-loop matching sends the same original infinity-link label to its retained affine phase owner. -/
theorem ownerMatching_of_loop_label (actual : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners actual.phase.phase.selected) {sheet : Fin sheets} {point : Gaussian.Basic.Canonical}
    {inside : (Deck.Orbit.box actual.phase.phase.selected sheet).Contains point}
    (coordinates : Coordinates.AtPoint actual.phase.phase.selected sheet point inside)
    (nonzero : point ≠ 0) (owners : coordinates.FibreOwners nonzero) (index : Fin sheets) :
    (ownerMatching_of_loop actual bank coordinates nonzero owners).forward
      ((unitLabels actual.phase.phase).forward index) =
      owners.index index := by
  let distinct := coordinates.values_distinct_of_loop actual bank
    (GeometricApproximation.exactPossibleApart point nonzero)
  change (owners.matching distinct).forward
    ((unitLabels actual.phase.phase).backward ((unitLabels actual.phase.phase).forward index)) = _
  rw [backward_forward]
  exact owners.matching_forward distinct index

/-- The same original infinity-link turn advances the saved-loop matching to its actual next affine phase owner. -/
theorem ownerMatching_of_loop_link (actual : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (bank : PhaseOwners actual.phase.phase.selected) {sheet : Fin sheets} {point : Gaussian.Basic.Canonical}
    {inside : (Deck.Orbit.box actual.phase.phase.selected sheet).Contains point}
    (coordinates : Coordinates.AtPoint actual.phase.phase.selected sheet point inside)
    (nonzero : point ≠ 0) (owners : coordinates.FibreOwners nonzero) (index : Fin sheets) :
    (ownerMatching_of_loop actual bank coordinates nonzero owners).forward
      (curve.infinityLink.forward ((unitLabels actual.phase.phase).forward index)) =
    (coordinates.phasePermutation_of_loop actual bank nonzero owners).forward
      ((ownerMatching_of_loop actual bank coordinates nonzero owners).forward
        ((unitLabels actual.phase.phase).forward index)) := by
  rw [unitLabels_successor, ownerMatching_of_loop_label, ownerMatching_of_loop_label]
  exact (coordinates.phasePermutation_of_loop_forward actual bank nonzero owners index).symm

/-- Compare the original affine owner programs using the retained unit-orbit reading.

The affine phase reading and the infinity-link unit reading use the same
inverse-degree phase quotient. Scalar transport retains the original
unrotated affine y name, both complete owner banks and their actual programs.
-/
private def ownerMatching_reading_from_unit
    (prepared : Power.Unit.Circuit.Phase curve.rootDegree curve.sheetsAtLeastTwo)
    (unitOwners : PhaseOwners prepared.selected) {sheet : Fin sheets} {point : Gaussian.Basic.Canonical}
    {inside : (Deck.Orbit.box prepared.selected sheet).Contains point}
    (coordinates : Coordinates.AtPoint prepared.selected sheet point inside)
    (nonzero : point ≠ 0) (owners : coordinates.FibreOwners nonzero)
    (matching : Bijection sheets sheets) (index : Fin sheets)
    (label : matching.forward ((unitLabels prepared).forward index) = owners.index index)
    (units : NamedEquivalent (unitOwners.reading ((unitLabels prepared).forward index)).name
      (CoherentNamed.divPower (CoherentNamed.Coherence.exact 1) prepared.selected.value prepared.selected.apart
        (curve.polynomial.natDegree * index.val)).name) :
    NamedEquivalent
      (curve.toCurve.sheetValues (point ^ curve.toCurve.infinityBasePower)⁻¹ (coordinates.fibreNonzero nonzero)
        (matching.forward
          ((unitLabels prepared).forward index))).value.name
      (CoherentNamed.mul (coordinates.referenceValue (GeometricApproximation.exactPossibleApart point nonzero))
        (unitOwners.reading ((unitLabels prepared).forward index))).name := by
  rw [label]
  let apart := GeometricApproximation.exactPossibleApart point nonzero
  let original := coordinates.referenceValue apart
  have representation := coordinates.value_equivalent apart index
  change NamedEquivalent (coordinates.value apart index).name
    (CoherentNamed.divPower original prepared.selected.value prepared.selected.apart
      (index.val * curve.toCurve.infinityRootPower)).name at representation
  have countSame : index.val * curve.toCurve.infinityRootPower = curve.polynomial.natDegree * index.val :=
    (congrArg (fun power => index.val * power) curve.infinityRootPower_eq).trans (Nat.mul_comm _ _)
  have nameSame := congrArg (fun count =>
    (CoherentNamed.divPower original prepared.selected.value prepared.selected.apart count).name) countSame
  have quotient := Eq.mp (congrArg (fun name => NamedEquivalent (coordinates.value apart index).name name) nameSame)
    representation
  have scale := CoherentNamed.divPower.scale_unitQuotient original prepared.selected.value prepared.selected.apart
    (curve.polynomial.natDegree * index.val)
  have replace := Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects original original
    (CoherentNamed.divPower (CoherentNamed.Coherence.exact 1) prepared.selected.value prepared.selected.apart
      (curve.polynomial.natDegree * index.val)) (unitOwners.reading ((unitLabels prepared).forward index))
    (NamedEquivalent.refl _) units.symm
  exact (owners.sheetEquivalent index).symm.trans (quotient.trans (scale.trans replace))

/-- The correspondence relates actual affine owner programs to the same original unit readings and reference y program.

The affine phase reading and the infinity-link unit reading use the same
inverse-degree phase quotient. Scalar transport retains the original
unrotated affine y name, both complete owner banks and their actual programs.
-/
def ownerMatching_reading (prepared : Power.Unit.Circuit.Phase curve.rootDegree curve.sheetsAtLeastTwo)
    (unitOwners : PhaseOwners prepared.selected) {sheet : Fin sheets} {point : Gaussian.Basic.Canonical}
    {inside : (Deck.Orbit.box prepared.selected sheet).Contains point}
    (coordinates : Coordinates.AtPoint prepared.selected sheet point inside) (cubic : sheets = 3)
    (nonzero : point ≠ 0) (owners : coordinates.FibreOwners nonzero) (index : Fin sheets) :
    NamedEquivalent
      (curve.toCurve.sheetValues (point ^ curve.toCurve.infinityBasePower)⁻¹ (coordinates.fibreNonzero nonzero)
        ((ownerMatching prepared coordinates cubic nonzero owners).forward
          ((unitLabels prepared).forward index))).value.name
      (CoherentNamed.mul (coordinates.referenceValue (GeometricApproximation.exactPossibleApart point nonzero))
        (unitOwners.reading ((unitLabels prepared).forward index))).name :=
  ownerMatching_reading_from_unit prepared unitOwners coordinates nonzero owners
    (ownerMatching prepared coordinates cubic nonzero owners) index
    (ownerMatching_label prepared coordinates cubic nonzero owners index)
    (unitLabels_reading prepared unitOwners cubic index)

/-- The saved-loop correspondence compares the same original affine and unit owner programs.

The affine phase reading and the infinity-link unit reading use the same
inverse-degree phase quotient. Scalar transport retains the original
unrotated affine y name, both complete owner banks and their actual programs.
-/
def ownerMatching_reading_of_loop
    (actual : Loop.Prepared curve.rootDegree curve.sheetsAtLeastTwo)
    (unitOwners : PhaseOwners actual.phase.phase.selected) {sheet : Fin sheets} {point : Gaussian.Basic.Canonical}
    {inside : (Deck.Orbit.box actual.phase.phase.selected sheet).Contains point}
    (coordinates : Coordinates.AtPoint actual.phase.phase.selected sheet point inside)
    (nonzero : point ≠ 0) (owners : coordinates.FibreOwners nonzero) (index : Fin sheets) :
    NamedEquivalent
      (curve.toCurve.sheetValues (point ^ curve.toCurve.infinityBasePower)⁻¹ (coordinates.fibreNonzero nonzero)
        ((ownerMatching_of_loop actual unitOwners coordinates nonzero owners).forward
          ((unitLabels actual.phase.phase).forward index))).value.name
      (CoherentNamed.mul (coordinates.referenceValue (GeometricApproximation.exactPossibleApart point nonzero))
        (unitOwners.reading ((unitLabels actual.phase.phase).forward index))).name :=
  ownerMatching_reading_from_unit actual.phase.phase unitOwners coordinates nonzero owners
    (ownerMatching_of_loop actual unitOwners coordinates nonzero owners) index
    (ownerMatching_of_loop_label actual unitOwners coordinates nonzero owners index)
    (unitLabels_reading_of_loop actual unitOwners index)

end Purelib.Curves.Superelliptic.Charts.Infinity.Attachment
