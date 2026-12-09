module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.Observations.Readings
public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.Normalization.Reciprocal
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.Normalization
import Purelib.Curves.Superelliptic.Infinity.FibreMatching.HigherPower
import Purelib.Curves.Superelliptic.Infinity.FibreMatching.AffineSelection
import Purelib.Curves.Superelliptic.Infinity.Parameters.Realization
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.Geometric
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Apart.Exact
import Purelib.Data.Fin.Bijection.Decomposition.Positions

open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation.OuterRadius

/-!
# Preparing and paying component observations

The retained higher signed comparison prepares its one selected unit and normalization.
A paid unit-power sample belongs to the original leading-power component box.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates (Progressive)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

section PointViews

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {time : Rational} {inside : 0 ≤ time ∧ time ≤ 1}
  {point : Canonical} {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}
  {roots : payment.ParameterRoots point outside requested} {inputs : roots.Inputs}
  {matched : ParameterRoots.FibreMatchingAt roots inputs}
  {readings : Occurrence.Samples (saved.occurrences.get source) coordinates sheet time inside}

section ObservationProducer

variable (curve prepared charts roots inputs matched readings)

/-- Materialize one signed comparison's actual saved unit and normalization before point-comparison requests.

Only its existing input preparation is consumed. The original affine
normalization factor takes this one actual unit value and the same signed
comparison; the upper default unit materializer is not called again.
-/
def prepareComponentObservation
    (compared : SourceComparison saved payment source coordinates sheet roots inputs matched readings) :
    ComponentObservation compared := by
  let matching := ParameterRoots.FibreMatchingAt.matching matched
  let label := (ParameterRoots.FibreMatchingAt.SignedComparison.choice compared).index
  let position := (OuterRadius.ParameterRoots.FibreMatching.positions matching).get label
  have positionRead : position = compared.position := (SourceComparison.position_selected compared).symm
  let actualCoordinates := charts.coordinates position.1
  let index := roots.nativeIndex position.1 position.2
  let parameter := roots.parameter index
  let preparation := inputs.preparation position.1 position.2
  let unit := Progressive.InputPreparation.geometric actualCoordinates parameter preparation
  have unitRead : unit = (inputs.get position.1 position.2).geometric :=
    Progressive.InputPreparation.geometric_eq actualCoordinates parameter preparation
  let sourceValue := readings.geometric
  let apart := Name.Apart.Exact.exactApart point (payment.reciprocal_bound outside).1
  let division := OuterRadius.ParameterRoots.FibreMatching.division matching index
  let affine := OuterRadius.ParameterRoots.FibreMatching.get matching label
  let observed := CoherentNamed.ofApproximation sourceValue.toApproximation
  let actualNamed := OuterRadius.AffineSelection.normalized_equivalent affine division unit unitRead
    (CoherentNamed.Coherence.exact point) observed apart affine.baseEquivalent
    (ParameterRoots.FibreMatchingAt.SignedComparison.value compared)
  let normalized := prepareNormalizedReadings sourceValue unit point (payment.reciprocal_bound outside).1
    apart curve.infinityBasePower curve.infinityRootPower actualNamed
  exact ⟨⟨position, positionRead⟩, ⟨unit, unitRead⟩, normalized⟩

end ObservationProducer

end PointViews

namespace ComponentObservation

variable (curve prepared charts)

/-- Every paid observation of the supplied signed source has its original unit-power box membership.

The full statement retains the original powers, movement/radius payment,
root/Input and signed-comparison owners, cached observation and independent
sample index. The paid output belongs to the same retained component box;
the condition keeps its original argument position and mode.
-/
@[expose] def UnitPowerMembership : Prop :=
  ∀ (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {powers : LeadingPowers charts} {additional : Option (List Rational)}
    (movement : PowerPayments powers movementStart)
    (payment : OuterRadius retained (some (combinedWidths movement.widths.val additional)))
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    {time : Rational} {inside : 0 ≤ time ∧ time ≤ 1} {point : Canonical}
    {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}
    (roots : payment.ParameterRoots point outside requested) (inputs : roots.Inputs)
    (matched : ParameterRoots.FibreMatchingAt roots inputs)
    (readings : Occurrence.Samples (saved.occurrences.get source) coordinates sheet time inside)
    (compared : SourceComparison saved payment source coordinates sheet roots inputs matched readings)
    (observation : ComponentObservation compared) (index : Nat)
    (_later : PowerPayments.OutputPaid movement compared.component index),
    LeadingPowers.Contains powers compared.component
      (observation.normalization.unitPower.source.sample index)

/-- A paid reading of the saved unit power belongs to its actual retained component box.

The same source comparison supplies the original component and native
position. Its saved input, common-radius bound and output request pay
source-box membership; the observation's two scalar readbacks transport
that bound to its retained power program at this independently supplied index.
-/
theorem unit_power_inside :
    UnitPowerMembership (sheets := sheets) curve prepared charts
      (coefficients := coefficients) (rows := rows) (start := start) (retained := retained)
      (neighborhoods := neighborhoods) (higher := higher) (movementStart := movementStart) :=
  fun _saved {powers} {additional} movement payment _source _coordinates _sheet
      {_time} {_inside} {point} {outside} {requested}
      roots inputs _matched _readings compared observation index later =>
    let position := compared.position
    let paid : PowerPayments.OutputPaid movement position.1 index := later
    let original : LeadingPowers.Contains powers position.1
        ((inputs.get position.1 position.2).geometric.sample index ^ curve.infinityBasePower) :=
      OuterRadius.ParameterRoots.Inputs.power_inside
        (sheets := sheets) curve prepared charts (coefficients := coefficients) (rows := rows)
        (start := start) (retained := retained) (movementStart := movementStart)
        (powers := powers) (additional := additional) movement payment
        (point := point) (outside := outside) (requested := requested)
        roots inputs position index paid
    let powerRead := observation.unit_power_sample index
    Eq.mpr (congrArg (LeadingPowers.Contains powers position.1) powerRead) original

end ComponentObservation

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
