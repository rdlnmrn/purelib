module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Deck.Fibres
public import Purelib.Curves.Superelliptic.Differentials.FaceProbes.Owners
public import Purelib.RootIsolation.Power.MeshCoords.Evaluation.Probes.FibreCoefficients
public import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power
import Purelib.Approximation.Gaussian.Division.Cancellation
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Data.Vector.Dependent
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Data.Fin.Bijection.Basic

/-! # Transport the original infinity phase through the saved affine probe matching -/

namespace Purelib.Curves.Superelliptic.Curve

open Purelib
open Purelib.Data
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Geometric (GeometricApproximation)
open Name.Basic (Named)
open Name.Coherent (CoherentNamed)
open Name.Coherent.CoherentNamed
open Name.Coherent.Arithmetic.Product
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Region.Budget.Mesh.Coordinates (ProbeQueries QueryAt)
open Charts.Infinity
open Deck

/-- Dividing by the rotated root moves the original inverse phase power into a single coefficient. -/
private def row_phase (coefficient source target phase : CoherentNamed)
    (sourceApart : Named.Apart source.name) (targetApart : Named.Apart target.name)
    (phaseApart : Named.Apart phase.name) (step power : Nat)
    (rootRead : NamedEquivalent target.name (divPower source phase phaseApart step).name) :
    NamedEquivalent (divPower coefficient target targetApart power).name
      (divPower (mul coefficient (Name.Coherent.Power.namedPower phase (step * power)))
        source sourceApart power).name := by
  let sourcePower := Name.Coherent.Power.namedPower source power
  let targetPower := Name.Coherent.Power.namedPower target power
  let factor := Name.Coherent.Power.namedPower phase (step * power)
  let rotated := divPower source phase phaseApart step
  let value := divPower coefficient target targetApart power
  let scaled := mul coefficient factor
  let restored := divPower scaled source sourceApart power
  have targetRead :=
    (Name.Coherent.Power.namedPower_respects target rotated rootRead power).trans
      (divPower.power_equivalent source phase phaseApart step power)
  have combined : NamedEquivalent (mul targetPower factor).name sourcePower.name :=
    (Congruence.coherentMul_respects targetPower (divPower sourcePower phase phaseApart (step * power))
      factor factor targetRead (NamedEquivalent.refl _)).trans
        (divPower.mul_cancel sourcePower phase phaseApart (step * power))
  have aligned : NamedEquivalent (mul value sourcePower).name scaled.name :=
    (Congruence.coherentMul_respects value value sourcePower (mul targetPower factor)
      (NamedEquivalent.refl _) combined.symm).trans
        ((Laws.coherentMul_assoc value targetPower factor).symm.trans
          (Congruence.coherentMul_respects (mul value targetPower) coefficient factor factor
            (divPower.mul_cancel coefficient target targetApart power) (NamedEquivalent.refl _)))
  exact Division.Cancellation.coherentMul_cancel_namedPower_right source value restored sourceApart power
    (aligned.trans (divPower.mul_cancel scaled source sourceApart power).symm)

variable {degree : Nat.Positive.RootDegree} {curve : CoprimeCurve degree.value} {ambient : Box}
  {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial ambient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Mesh.Coordinates mesh}
  {count : Nat} {selected : Deck.Phase curve} {sheet : Fin degree.value} {parameter : Canonical}
  {inside : (Orbit.box selected sheet).Contains parameter}

/-- A change of presentation of the same exact affine base preserves the original sheet at its original index. -/
private theorem sheetValue_same_base (curve : Curve degree.value) (first last : Canonical)
    (firstNonzero : curve.polynomial.eval first ≠ 0) (lastNonzero : curve.polynomial.eval last ≠ 0)
    (same : first = last) (index : Fin degree.value) :
    (curve.sheetValues first firstNonzero index).value.name =
      (curve.sheetValues last lastNonzero index).value.name := by
  cases same
  rfl

/-- The identical retained phase and apartness transport a repeated quotient without representing it again. -/
private theorem divPower_phase_eq (numerator first last : CoherentNamed)
    (firstApart : Named.Apart first.name) (lastApart : Named.Apart last.name)
    (same : first = last) (sameApart : HEq firstApart lastApart) (power : Nat) :
    (divPower numerator first firstApart power).name = (divPower numerator last lastApart power).name := by
  cases same
  cases sameApart
  rfl

/-- The original three-cycle on the affine owner bank, transported to the saved probe labels.

The original probe-to-affine bijection supplies both directions.
The selected owner phase is the existing cyclic affine fibre action.
-/
public def probePhasePermutation (queries : ProbeQueries mesh coordinates count)
    (bounds : Mesh.Coordinates.Evaluations.Bounds mesh coordinates) (probe : Fin count)
    (ordinary : curve.toCurve.FibreOwners (queries.affinePoint probe) (queries.affinePoint_nonzero probe)
      (queries.affineSheetReading probe))
    (orbit : Orbit.Coordinates.AtPoint selected sheet parameter inside) (cubic : degree.value = 3)
    (nonzero : parameter ≠ 0) (owners : orbit.FibreOwners nonzero)
    (_sameBase : queries.affinePoint probe = (parameter ^ curve.toCurve.infinityBasePower)⁻¹) :
    Bijection degree.value degree.value :=
  (queries.affineOwnerMatching bounds probe ordinary).reverse.conjugate (orbit.phasePermutation cubic nonzero owners)

/-- The same complete affine-fibre phase action remains a three-cycle on the saved probe's physical labels. -/
public theorem probePhasePermutation_isSingleCycle (queries : ProbeQueries mesh coordinates count)
    (bounds : Mesh.Coordinates.Evaluations.Bounds mesh coordinates) (probe : Fin count)
    (ordinary : curve.toCurve.FibreOwners (queries.affinePoint probe) (queries.affinePoint_nonzero probe)
      (queries.affineSheetReading probe))
    (orbit : Orbit.Coordinates.AtPoint selected sheet parameter inside) (cubic : degree.value = 3)
    (nonzero : parameter ≠ 0) (owners : orbit.FibreOwners nonzero)
    (sameBase : queries.affinePoint probe = (parameter ^ curve.toCurve.infinityBasePower)⁻¹) :
    Bijection.IsSingleCycle (probePhasePermutation queries bounds probe ordinary orbit cubic nonzero owners sameBase) :=
  Bijection.IsSingleCycle.conjugate (queries.affineOwnerMatching bounds probe ordinary).reverse
    (orbit.phasePermutation_isSingleCycle cubic nonzero owners)

/-- On a common affine base, the matched saved probe's successor reads the original phase quotient.

Both existing matchings are used at the same affine owner. The phase
factor retains the original infinity root power, including the final
wrap of the three-cycle.
-/
public def probePhasePermutation_read (queries : ProbeQueries mesh coordinates count)
    (bounds : Mesh.Coordinates.Evaluations.Bounds mesh coordinates) (probe : Fin count)
    (ordinary : curve.toCurve.FibreOwners (queries.affinePoint probe) (queries.affinePoint_nonzero probe)
      (queries.affineSheetReading probe))
    (orbit : Orbit.Coordinates.AtPoint selected sheet parameter inside) (cubic : degree.value = 3)
    (nonzero : parameter ≠ 0) (owners : orbit.FibreOwners nonzero)
    (sameBase : queries.affinePoint probe = (parameter ^ curve.toCurve.infinityBasePower)⁻¹)
    (action : Bijection degree.value degree.value)
    (action_eq : action = probePhasePermutation queries bounds probe ordinary orbit cubic nonzero owners sameBase)
    (phaseValue : CoherentNamed) (phaseValue_eq : phaseValue = selected.value)
    (phaseApart : Named.Apart phaseValue.name) (phaseApart_eq : HEq phaseApart selected.apart)
    (index : Fin degree.value) :
    NamedEquivalent (queries.affineSheetReading probe (action.forward index)).name
      (CoherentNamed.divPower (queries.affineSheetReading probe index) phaseValue phaseApart
        curve.toCurve.infinityRootPower).name := by
  let fromProbe := queries.affineOwnerMatching bounds probe ordinary
  let apart := GeometricApproximation.exactPossibleApart parameter nonzero
  let distinct := orbit.values_distinct cubic apart
  let fromOrbit := owners.matching distinct
  let orbitIndex := fromOrbit.backward (fromProbe.forward index)
  let originalAction := orbit.phasePermutation cubic nonzero owners
  have firstIndex : owners.index orbitIndex = fromProbe.forward index :=
    (owners.matching_forward distinct orbitIndex).symm.trans (fromOrbit.forward_backward _)
  have targetIndex : fromProbe.forward (action.forward index) =
      originalAction.forward (owners.index orbitIndex) := by
    rw [action_eq]
    change fromProbe.forward (fromProbe.backward (originalAction.forward (fromProbe.forward index))) = _
    exact (fromProbe.forward_backward _).trans (congrArg originalAction.forward firstIndex.symm)
  let x := queries.affinePoint probe
  let infinityBase := (parameter ^ curve.toCurve.infinityBasePower)⁻¹
  have toOrbit (label : Fin degree.value) :=
    (queries.affineOwnerMatching_read bounds probe ordinary label).transport rfl
      (sheetValue_same_base curve.toCurve x infinityBase (queries.affinePoint_nonzero probe)
        (orbit.fibreNonzero nonzero) sameBase (fromProbe.forward label))
  have firstRead :=
    ((toOrbit index).transport rfl (congrArg (fun label =>
      (curve.toCurve.sheetValues infinityBase (orbit.fibreNonzero nonzero) label).value.name)
      firstIndex.symm)).trans (owners.sheetEquivalent orbitIndex).symm
  have arrived :=
    (toOrbit (action.forward index)).transport rfl (congrArg (fun label =>
      (curve.toCurve.sheetValues infinityBase (orbit.fibreNonzero nonzero) label).value.name) targetIndex)
  let orbitValue := orbit.value apart orbitIndex
  have retainedPhase := divPower_phase_eq orbitValue selected.value phaseValue selected.apart phaseApart
    phaseValue_eq.symm phaseApart_eq.symm curve.toCurve.infinityRootPower
  have rotated := (orbit.phasePermutation_reading cubic nonzero owners orbitIndex).transport rfl retainedPhase
  have source := CoherentNamed.divPower.respects orbitValue (queries.affineSheetReading probe index)
    phaseValue phaseValue phaseApart phaseApart firstRead.symm (NamedEquivalent.refl _)
    curve.toCurve.infinityRootPower
  exact arrived.trans (rotated.trans source)

/-- The three recovered rows at the actual next probe sheet carry their original phase characters.

Both roots use the original region's paid floor. The physical action comes
from the same exact affine owner on the overlap and the phase keeps its
already prepared name and apartness. A denominator row is
multiplied by the retained phase to its denominator power times the
original root power. The zero-power row is therefore invariant.
-/
public def probePhasePermutation_rows (queries : ProbeQueries mesh coordinates count)
    (bounds : Mesh.Coordinates.Evaluations.Bounds mesh coordinates) (probe : Fin count)
    (ordinary : curve.toCurve.FibreOwners (queries.affinePoint probe) (queries.affinePoint_nonzero probe)
      (queries.affineSheetReading probe))
    (orbit : Orbit.Coordinates.AtPoint selected sheet parameter inside) (cubic : degree.value = 3)
    (nonzero : parameter ≠ 0) (owners : orbit.FibreOwners nonzero)
    (sameBase : queries.affinePoint probe = (parameter ^ curve.toCurve.infinityBasePower)⁻¹)
    (action : Bijection degree.value degree.value)
    (action_eq : action = probePhasePermutation queries bounds probe ordinary orbit cubic nonzero owners sameBase)
    (phaseValue : CoherentNamed) (phaseValue_eq : phaseValue = selected.value)
    (phaseApart : Named.Apart phaseValue.name) (phaseApart_eq : HEq phaseApart selected.apart)
    (readings : Fin degree.value → CoherentNamed) (index : Fin degree.value)
    {current : Nat} (payment : QueryAt.UniformPayment clearance current)
    (coefficients : {value : Data.Vector GeometricApproximation 3 //
      value = queries.cubicFibreCoefficients bounds cubic probe readings}) :
    let source := queries.get probe index
    let target := queries.get probe (action.forward index)
    let first := payment.apartTail source source.geometric rfl
    let last := payment.apartTail target target.geometric rfl
    DependentVector fun row : Fin 3 =>
      let coefficient := CoherentNamed.ofApproximation (coefficients.val row).toApproximation
      NamedEquivalent (divPower coefficient last.value last.apart row.val).name
        (divPower (mul coefficient (Name.Coherent.Power.namedPower phaseValue
          (curve.toCurve.infinityRootPower * row.val))) first.value first.apart row.val).name := by
  let source := queries.get probe index
  let target := queries.get probe (action.forward index)
  let first := payment.apartTail source source.geometric rfl
  let last := payment.apartTail target target.geometric rfl
  let rootPower := curve.toCurve.infinityRootPower
  have actual := probePhasePermutation_read queries bounds probe ordinary orbit cubic nonzero owners sameBase
    action action_eq phaseValue phaseValue_eq phaseApart phaseApart_eq index
  have sourceRead := (GeometricApproximation.ApartTail.equivalent first).transport
    (queries.affineSheetReading_name probe index).symm rfl
  have targetRead := (GeometricApproximation.ApartTail.equivalent last).symm.transport rfl
    (queries.affineSheetReading_name probe (action.forward index)).symm
  have retained :=
    targetRead.trans
      (actual.trans (divPower.respects (queries.affineSheetReading probe index) first.value
        phaseValue phaseValue phaseApart phaseApart sourceRead (NamedEquivalent.refl _) rootPower))
  exact DependentVector.ofFn fun row =>
    let coefficient := CoherentNamed.ofApproximation (coefficients.val row).toApproximation
    row_phase coefficient first.value last.value phaseValue first.apart last.apart phaseApart
      rootPower row.val retained

end Purelib.Curves.Superelliptic.Curve
