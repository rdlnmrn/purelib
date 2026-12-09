module

import Purelib.RootIsolation.Owner.Local.Fibre.Neighborhood
import Purelib.RootIsolation.Owner.Local.Fibre.Derivative
import Purelib.RootIsolation.Track.Inverse.Power
import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
import Purelib.Calculus.Jet.Progressive.Quadratic.Trace.CCL.Request
import Purelib.RootIsolation.Owner.Family.Transport
import Purelib.RootIsolation.Progressive.Power.Frame.Basic
import Purelib.Polynomial.Dense.Gaussian.Derivative.Separation.Bezout
import Purelib.Polynomial.Power.Gaussian.Squarefree

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Calculus.Jet.Progressive
open Purelib.Riemann
open Purelib.RootIsolation.Track

/-! # Local inversion at the original isolated roots of a quintic polynomial -/

namespace TestPurelib.RootIsolation.PolynomialFibres

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

/-- The retained positive degree of the quintic branch polynomial. -/
private def degree : Nat.Positive.RootDegree := ⟨5, by decide⟩

/-- The original quintic polynomial with five independently isolated branch occurrences. -/
private def polynomial := Power.Gaussian.rootPolynomial 1 degree

/-- The same complete quintic owner family, reindexed by its original polynomial and degree laws. -/
private def owners : Owner.Family.Basic.OwnerFamily polynomial 5 :=
  let frame := Progressive.Power.Frame.Basic.chamberFrame (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0)
    degree (by decide)
  Owner.Family.Transport.castOwnerFamilyFull
    (Progressive.Power.Frame.Basic.chamberFrame_polynomial (by decide) degree (by decide))
    (Progressive.Power.Frame.Basic.chamberFrame_degree (by decide) degree (by decide)) frame.chamber.owners

/-- The original quintic squarefree certificate supplies local derivative separation on each retained owner box. -/
private def separation (index : Fin 5) :=
  Dense.Gaussian.Derivative.Separation.Bezout.ofSquarefree
    (Power.Gaussian.Squarefree.squarefree (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) degree)
    (owners.owner index).box

/-- Actual nearby constant fibres are extracted from the original quintic occurrence at every positive accuracy.

Only the original source separation and two scalar target bounds are
supplied. The client computes target elimination without a squarefree
certificate for the translated target polynomial.
-/
private def nearbyFibre (index : Fin 5) (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < (owners.owner index).clearance.bound)
    (derivativeSmall : Gaussian.Norm.Basic.normSq target ≤ (separation index).threshold / 4)
    (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  Owner.Local.Fibre.canonicalExtraction (owners.owner index)
    (Power.Gaussian.Bezout.polynomial_nonzero 1 degree)
    (by unfold polynomial; rw [Power.Gaussian.rootPolynomial_degree]; decide)
    (separation index) target small derivativeSmall positive

/-- Every extracted nearby quintic occurrence remains strictly inside its own original branch owner. -/
private theorem nearbyFibre_strict (index : Fin 5) (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < (owners.owner index).clearance.bound)
    (derivativeSmall : Gaussian.Norm.Basic.normSq target ≤ (separation index).threshold / 4)
    (epsilon : Fraction.Rational) (positive : 0 < epsilon) :
    (nearbyFibre index target small derivativeSmall epsilon positive).box.StrictInterior
      (owners.owner index).box :=
  (nearbyFibre index target small derivativeSmall epsilon positive).strictCurrent

/-- The same cached nearby-fibre extraction retains winding four and its requested squared-diagonal bound. -/
private theorem nearbyFibre_winding_and_accuracy (index : Fin 5) (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < (owners.owner index).clearance.bound)
    (derivativeSmall : Gaussian.Norm.Basic.normSq target ≤ (separation index).threshold / 4)
    (epsilon : Fraction.Rational) (positive : 0 < epsilon) :
    let output := nearbyFibre index target small derivativeSmall epsilon positive
    Winding.Box.Basic.quadrupledBoxWinding (Dense.Gaussian.Fibre.polynomial polynomial target) output.box = 4 ∧
      output.box.diagonalSq ≤ epsilon ^ 2 := by
  intro output
  exact ⟨output.rawWindingFour, output.diagonalSq_le⟩

/-- The original zero target needs no extra target-side squarefreeness witness at any requested accuracy. -/
private def originalFibre (index : Fin 5) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  nearbyFibre index 0
    (by rw [Gaussian.Norm.Basic.normSq_zero]; exact (owners.owner index).clearance.positive)
    (by rw [Gaussian.Norm.Basic.normSq_zero]; exact
      (Fraction.Order.Field.div_pos_direct (separation index).threshold_pos (by decide)).le)
    epsilon positive

/-- The same source occurrence supports a persistent track for every target meeting its two local budgets. -/
private def nearbyTrack (index : Fin 5) (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < (owners.owner index).clearance.bound)
    (derivativeSmall : Gaussian.Norm.Basic.normSq target ≤ (separation index).threshold / 4) :=
  Owner.Local.Fibre.track (owners.owner index)
    (Power.Gaussian.Bezout.polynomial_nonzero 1 degree)
    (by unfold polynomial; rw [Power.Gaussian.rootPolynomial_degree]; decide)
    (separation index) target small derivativeSmall

/-- Every retained state of the persistent fibre track stays inside the exact original branch occurrence. -/
private theorem nearbyTrack_retains_source (index : Fin 5) (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < (owners.owner index).clearance.bound)
    (derivativeSmall : Gaussian.Norm.Basic.normSq target ≤ (separation index).threshold / 4) (stage : Nat) :
    (RootContinuation.CoherentRoot.state (nearbyTrack index target small derivativeSmall) stage).box.Refines
      (owners.owner index).box :=
  (RootContinuation.CoherentRoot.state (nearbyTrack index target small derivativeSmall) stage).refinesAmbient

/-- Every original persistent sample meets the geometric residual allowance for the quintic target equation. -/
private theorem nearbyTrack_residual (index : Fin 5) (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < (owners.owner index).clearance.bound)
    (derivativeSmall : Gaussian.Norm.Basic.normSq target ≤ (separation index).threshold / 4) (stage : Nat) :
    let retained := nearbyTrack index target small derivativeSmall
    Gaussian.Norm.Basic.normSq
        (polynomial.eval ((RootContinuation.CoherentRoot.approximation retained).sample stage) - target) ≤
      quarterRadius
        (RootContinuation.CoherentRoot.residualScale _ (owners.owner index).box retained) stage :=
  Owner.Local.Fibre.track_sample_residual (owners.owner index)
    (Power.Gaussian.Bezout.polynomial_nonzero 1 degree)
    (by unfold polynomial; rw [Power.Gaussian.rootPolynomial_degree]; decide)
    (separation index) target small derivativeSmall stage

/-- A persistent request retains winding four, strict source nesting, accuracy and all four original ambient lines. -/
private theorem nearbyTrack_refinement (index : Fin 5) (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < (owners.owner index).clearance.bound)
    (derivativeSmall : Gaussian.Norm.Basic.normSq target ≤ (separation index).threshold / 4)
    (epsilon : Fraction.Rational) (positive : 0 < epsilon) :
    let retained := nearbyTrack index target small derivativeSmall
    let next := retained.refine retained.initial epsilon positive
    Winding.Box.Basic.quadrupledBoxWinding (Dense.Gaussian.Fibre.polynomial polynomial target) next.box = 4 ∧
      next.box.StrictInterior (owners.owner index).box ∧ next.box.diagonalSq ≤ epsilon ^ 2 := by
  intro retained next
  exact ⟨next.rawWindingFour, retained.strict retained.initial epsilon positive,
    retained.accurate retained.initial epsilon positive⟩

/-- The actual named quintic inverse satisfies its original polynomial equation for every locally permitted target. -/
private def nearbyTrack_equation (index : Fin 5) (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < (owners.owner index).clearance.bound)
    (derivativeSmall : Gaussian.Norm.Basic.normSq target ≤ (separation index).threshold / 4) :
    Equivalence.NamedEquivalent
      (Horner.polynomialEval polynomial
        (RootContinuation.CoherentRoot.named (nearbyTrack index target small derivativeSmall))).name
      (Name.Basic.Named.exact target) :=
  Owner.Local.Fibre.value_equation (owners.owner index)
    (Power.Gaussian.Bezout.polynomial_nonzero 1 degree)
    (by unfold polynomial; rw [Power.Gaussian.rootPolynomial_degree]; decide)
    (separation index) target small derivativeSmall

/-- The inverse equation answers arbitrary positive equality requests from the original two starting indices. -/
private def nearbyTrack_request (index : Fin 5) (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < (owners.owner index).clearance.bound)
    (derivativeSmall : Gaussian.Norm.Basic.normSq target ≤ (separation index).threshold / 4)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  (nearbyTrack_equation index target small derivativeSmall).compare leftStart rightStart epsilon positive

/-- The same inverse name also has operational zero value for its actual translated defining polynomial. -/
private def nearbyTrack_fibre_equation (index : Fin 5) (target : Gaussian.Basic.Canonical)
    (small : Gaussian.Norm.Basic.normSq target < (owners.owner index).clearance.bound)
    (derivativeSmall : Gaussian.Norm.Basic.normSq target ≤ (separation index).threshold / 4) :
    Equivalence.NamedEquivalent
      (Horner.polynomialEval (Dense.Gaussian.Fibre.polynomial polynomial target)
        (RootContinuation.CoherentRoot.named (nearbyTrack index target small derivativeSmall))).name
      (Name.Basic.Named.exact 0) :=
  RootContinuation.CoherentRoot.polynomialEval_zero (nearbyTrack index target small derivativeSmall) (by
    unfold polynomial
    rw [Dense.Gaussian.Fibre.degree (Power.Gaussian.Bezout.polynomial_nonzero 1 degree)
      (by rw [Power.Gaussian.rootPolynomial_degree]; exact degree.positive)]
    rw [Power.Gaussian.rootPolynomial_degree]
    decide)

/-- Compute a positive inverse-target neighborhood from each exact original quintic branch occurrence. -/
private def neighborhood (index : Fin 5) :=
  Owner.Local.Fibre.Neighborhood.ofOwner (owners.owner index)
    (Power.Gaussian.Bezout.polynomial_nonzero 1 degree)
    (by unfold polynomial; rw [Power.Gaussian.rootPolynomial_degree]; decide)
    (separation index)

/-- The same branch neighborhood and its positive-power coordinate square are proper and contain zero. -/
private theorem neighborhood_nonempty (index : Fin 5) :
    (neighborhood index).box.Proper ∧ (neighborhood index).box.Contains 0 ∧
      (neighborhood index).powerBox.Proper ∧ (neighborhood index).powerBox.Contains 0 :=
  ⟨(neighborhood index).box_proper, (neighborhood index).zero_inside,
    (neighborhood index).powerBox_proper, (neighborhood index).powerBox_zero_inside⟩

/-- Every positive sheet power in the smaller coordinate square stays in the original inverse-target neighborhood. -/
private theorem neighborhood_power_inside (index : Fin 5) (sheets : Nat.Positive.RootDegree)
    (point : Gaussian.Basic.Canonical) (inside : (neighborhood index).powerBox.Contains point) :
    (neighborhood index).box.Contains (point ^ sheets.value) :=
  (neighborhood index).power_inside sheets point inside

/-- The actual branch inverse on the retained coordinate square solves the original polynomial equation for all powers.
-/
private def neighborhood_power_equation (index : Fin 5) (sheets : Nat.Positive.RootDegree)
    (point : Gaussian.Basic.Canonical) (inside : (neighborhood index).powerBox.Contains point) :
    Equivalence.NamedEquivalent
      (Horner.polynomialEval polynomial ((neighborhood index).powerValue sheets point inside)).name
      (Name.Basic.Named.exact (point ^ sheets.value)) :=
  (neighborhood index).powerValue_equation sheets point inside

/-- The same original occurrence and smaller coordinate square supply the three-sheet branch equation. -/
private def neighborhood_three_sheet_equation (index : Fin 5)
    (point : Gaussian.Basic.Canonical) (inside : (neighborhood index).powerBox.Contains point) :
    Equivalence.NamedEquivalent
      (Horner.polynomialEval polynomial ((neighborhood index).powerValue ⟨3, by decide⟩ point inside)).name
      (Name.Basic.Named.exact (point ^ 3)) :=
  neighborhood_power_equation index ⟨3, by decide⟩ point inside

/-- Every possible reading of each positive-power branch inverse stays inside its exact original quintic owner. -/
private theorem neighborhood_power_retains_owner (index : Fin 5) (sheets : Nat.Positive.RootDegree)
    (point : Gaussian.Basic.Canonical) (inside : (neighborhood index).powerBox.Contains point)
    (state : ((neighborhood index).powerValue sheets point inside).name.process.State)
    {reading : Gaussian.Basic.Canonical}
    (possible : ((neighborhood index).powerValue sheets point inside).name.process.Possible state reading) :
    (owners.owner index).box.Contains reading :=
  (neighborhood index).powerValue_possible_inside sheets point inside state possible

/-- Original branch equations answer every positive equality request from both independently supplied starting indices.
-/
private def neighborhood_power_request (index : Fin 5) (sheets : Nat.Positive.RootDegree)
    (point : Gaussian.Basic.Canonical) (inside : (neighborhood index).powerBox.Contains point)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  (neighborhood_power_equation index sheets point inside).compare leftStart rightStart epsilon positive

/-- Prepare the original positive-power inverse coordinate together with its actual derivative. -/
private def branchCoordinate (index : Fin 5) (sheets : Nat.Positive.RootDegree)
    (point : Gaussian.Basic.Canonical) (inside : (neighborhood index).powerBox.Contains point) :=
  (neighborhood index).powerCoordinate sheets point inside

/-- Derivative preparation preserves the exact original inverse coordinate for every positive sheet count. -/
private theorem branchCoordinate_original (index : Fin 5) (sheets : Nat.Positive.RootDegree)
    (point : Gaussian.Basic.Canonical) (inside : (neighborhood index).powerBox.Contains point) :
    (branchCoordinate index sheets point inside).value = (neighborhood index).powerValue sheets point inside :=
  (neighborhood index).powerCoordinate_value_eq sheets point inside

/-- The whole-ball derivative floor is paid by the original quintic occurrence's retained margin. -/
private theorem branchCoordinate_margin (index : Fin 5) (sheets : Nat.Positive.RootDegree)
    (point : Gaussian.Basic.Canonical) (inside : (neighborhood index).powerBox.Contains point) :
    (branchCoordinate index sheets point inside).apart.certificate.lowerSq = (separation index).margin / 8 :=
  (branchCoordinate index sheets point inside).lowerSq_eq

/-- The prepared derivative is actual source-polynomial derivative evaluation at the same original inverse coordinate.
-/
private def branchCoordinate_derivative (index : Fin 5) (sheets : Nat.Positive.RootDegree)
    (point : Gaussian.Basic.Canonical) (inside : (neighborhood index).powerBox.Contains point) :
    Equivalence.NamedEquivalent
      (Horner.polynomialEval (Dense.Gaussian.GCD.derivative polynomial)
        (branchCoordinate index sheets point inside).value).name
      (branchCoordinate index sheets point inside).derivative.name :=
  Owner.Local.Fibre.Neighborhood.Coordinate.derivative_equation (branchCoordinate index sheets point inside)

/-- The same retained reciprocal cancels actual quintic derivative evaluation at the branch inverse. -/
private def branchCoordinate_inverse (index : Fin 5) (sheets : Nat.Positive.RootDegree)
    (point : Gaussian.Basic.Canonical) (inside : (neighborhood index).powerBox.Contains point) :
    Equivalence.NamedEquivalent
      (Name.Coherent.CoherentNamed.mul (branchCoordinate index sheets point inside).inverseDerivative
        (Horner.polynomialEval (Dense.Gaussian.GCD.derivative polynomial)
          (branchCoordinate index sheets point inside).value)).name
      (Name.Basic.Named.exact 1) :=
  Owner.Local.Fibre.Neighborhood.Coordinate.inverseDerivative_mul_source (branchCoordinate index sheets point inside)

/-- Prepared three-sheet branch derivatives answer every finite cancellation request from both original start indices.
-/
private def branchCoordinate_three_sheet_request (index : Fin 5)
    (point : Gaussian.Basic.Canonical) (inside : (neighborhood index).powerBox.Contains point)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  (branchCoordinate_inverse index ⟨3, by decide⟩ point inside).compare leftStart rightStart epsilon positive

/-- Prepared inverse equation requests consume the same retained coordinate and its original source-track cache. -/
private def branchCoordinate_equation_request (index : Fin 5) (sheets : Nat.Positive.RootDegree)
    (point : Gaussian.Basic.Canonical) (inside : (neighborhood index).powerBox.Contains point)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  (Owner.Local.Fibre.Neighborhood.Coordinate.value_equation
    (branchCoordinate index sheets point inside)).compare leftStart rightStart epsilon positive

/-- Refine each original quintic occurrence to a computed source box paying its inverse Taylor budget. -/
private def inverseNeighborhood (index : Fin 5) :=
  Inverse.Neighborhood.ofTrack
    ((owners.owner index).track (by unfold polynomial; rw [Power.Gaussian.rootPolynomial_degree]; decide)
      (Power.Gaussian.Squarefree.squarefree (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) degree))
    (Power.Gaussian.Bezout.polynomial_nonzero 1 degree)
    (by unfold polynomial; rw [Power.Gaussian.rootPolynomial_degree]; decide) (separation index)

/-- The quantitatively small inverse source still belongs to its exact original quintic occurrence. -/
private theorem inverseNeighborhood_retains_owner (index : Fin 5) :
    (inverseNeighborhood index).state.box.Refines (owners.owner index).box :=
  (inverseNeighborhood index).refinesInitial

/-- Original quintic readings in the small source box satisfy a uniform inverse-displacement bound. -/
private theorem inverseNeighborhood_bound (index : Fin 5) (first second : Gaussian.Basic.Canonical)
    (firstInside : (inverseNeighborhood index).state.box.Contains first)
    (secondInside : (inverseNeighborhood index).state.box.Contains second)
    (residual : Gaussian.Norm.Basic.normSq (polynomial.eval second) ≤ (separation index).threshold) :
    Gaussian.Norm.Basic.normSq (first - second) ≤
      4 * Gaussian.Norm.Basic.normSq (polynomial.eval first - polynomial.eval second) / (separation index).margin :=
  (inverseNeighborhood index).inverse_bound firstInside secondInside residual

/-- Actual quintic inverse first jets retain a uniform factor from the original ambient Taylor bound and margin. -/
private theorem inverseNeighborhood_jet_factor (index : Fin 5) (first second : Gaussian.Basic.Canonical)
    (firstInside : (inverseNeighborhood index).state.box.Contains first)
    (secondInside : (inverseNeighborhood index).state.box.Contains second)
    (residual : Gaussian.Norm.Basic.normSq (polynomial.eval second) ≤ (separation index).threshold) :
    ((inverseNeighborhood index).jet firstInside secondInside residual).factor =
      16 * (inverseNeighborhood index).remainder / (separation index).margin ^ 3 :=
  (inverseNeighborhood index).jet_factor firstInside secondInside residual

/-- Two original cubic branch coordinates yield a checked inverse jet from their exact retained quintic samples. -/
private def inverseSampleJet_request (index : Fin 5) (firstPoint secondPoint : Gaussian.Basic.Canonical)
    (firstInside : (inverseNeighborhood index).fibre.powerBox.Contains firstPoint)
    (secondInside : (inverseNeighborhood index).fibre.powerBox.Contains secondPoint)
    (firstIndex secondStart : Nat) :=
  let retained := inverseNeighborhood index
  let first := retained.fibre.powerCoordinate ⟨3, by decide⟩ firstPoint firstInside
  let second := retained.fibre.powerCoordinate ⟨3, by decide⟩ secondPoint secondInside
  Inverse.Neighborhood.sampleJet first second firstIndex secondStart

/-- The cubic target increment, rather than just the sampled polynomial increment, has a paid first-order error bound.

The two coordinates belong to the same exact original quintic occurrence.
Their actual retained samples, computed derivative floor and translated-fibre
residual allowances appear in the conclusion, so the estimate covers finite
readings without identifying them with exact algebraic roots.
-/
private theorem inverseSampleJet_target_remainder (index : Fin 5) (firstPoint secondPoint : Gaussian.Basic.Canonical)
    (firstInside : (inverseNeighborhood index).fibre.powerBox.Contains firstPoint)
    (secondInside : (inverseNeighborhood index).fibre.powerBox.Contains secondPoint)
    (firstIndex secondStart : Nat) :
    let retained := inverseNeighborhood index
    let first := retained.fibre.powerCoordinate ⟨3, by decide⟩ firstPoint firstInside
    let second := retained.fibre.powerCoordinate ⟨3, by decide⟩ secondPoint secondInside
    Gaussian.Norm.Basic.normSq
        (first.input.sample firstIndex - second.input.sample (second.derivativeIndex secondStart) -
          (firstPoint ^ 3 - secondPoint ^ 3) / (Dense.Gaussian.GCD.derivative polynomial).eval
            (second.input.sample (second.derivativeIndex secondStart))) ≤
      32 * (16 * retained.remainder / (separation index).margin ^ 3) *
          (Gaussian.Norm.Basic.normSq (firstPoint ^ 3 - secondPoint ^ 3) +
            Inverse.Neighborhood.residualAllowance first firstIndex +
            Inverse.Neighborhood.residualAllowance second (second.derivativeIndex secondStart)) ^ 2 +
        4 * (Inverse.Neighborhood.residualAllowance first firstIndex +
          Inverse.Neighborhood.residualAllowance second (second.derivativeIndex secondStart)) /
          (separation index).margin := by
  dsimp only
  exact Inverse.Neighborhood.sample_inverse_remainder_le _ _ firstIndex secondStart

/-- The same two original cubic branch coordinates construct five synchronized progressive inverse-jet channels. -/
private def inverseJetTrace (index : Fin 5) (firstPoint secondPoint : Gaussian.Basic.Canonical)
    (firstInside : (inverseNeighborhood index).fibre.powerBox.Contains firstPoint)
    (secondInside : (inverseNeighborhood index).fibre.powerBox.Contains secondPoint) :=
  let retained := inverseNeighborhood index
  let first := retained.fibre.powerCoordinate ⟨3, by decide⟩ firstPoint firstInside
  let second := retained.fibre.powerCoordinate ⟨3, by decide⟩ secondPoint secondInside
  Inverse.Neighborhood.trace first second

/-- Quintic branch inverse jets satisfy the complete finite channel-radius, quadratic-law and bit-extension contract. -/
private theorem inverseJetTrace_request_contract (index : Fin 5) (firstPoint secondPoint : Gaussian.Basic.Canonical)
    (firstInside : (inverseNeighborhood index).fibre.powerBox.Contains firstPoint)
    (secondInside : (inverseNeighborhood index).fibre.powerBox.Contains secondPoint)
    (current : Nat) (target : Fraction.Rational) (positive : 0 < target) (count : Nat) :
    Quadratic.Trace.RequestContract
      (inverseJetTrace index firstPoint secondPoint firstInside secondInside) current target positive count :=
  (inverseJetTrace index firstPoint secondPoint firstInside secondInside).bitstream_and_quadratic_law
    current target positive count

/-- Progressive inverse outputs compare against the exact original retained quintic coordinate program. -/
private def inverseJetTrace_output_request (index : Fin 5) (firstPoint secondPoint : Gaussian.Basic.Canonical)
    (firstInside : (inverseNeighborhood index).fibre.powerBox.Contains firstPoint)
    (secondInside : (inverseNeighborhood index).fibre.powerBox.Contains secondPoint)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let retained := inverseNeighborhood index
  let first := retained.fibre.powerCoordinate ⟨3, by decide⟩ firstPoint firstInside
  let second := retained.fibre.powerCoordinate ⟨3, by decide⟩ secondPoint secondInside
  (Inverse.Neighborhood.trace_output_equivalent first second).compare leftStart rightStart target positive

/-- Progressive inverse slopes compare against the actual prepared derivative reciprocal of their original base. -/
private def inverseJetTrace_slope_request (index : Fin 5) (firstPoint secondPoint : Gaussian.Basic.Canonical)
    (firstInside : (inverseNeighborhood index).fibre.powerBox.Contains firstPoint)
    (secondInside : (inverseNeighborhood index).fibre.powerBox.Contains secondPoint)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let retained := inverseNeighborhood index
  let first := retained.fibre.powerCoordinate ⟨3, by decide⟩ firstPoint firstInside
  let second := retained.fibre.powerCoordinate ⟨3, by decide⟩ secondPoint secondInside
  (Inverse.Neighborhood.trace_slope_equivalent first second).compare leftStart rightStart target positive

/-- Progressive polynomial increments compare against the actual cubic-coordinate target difference. -/
private def inverseJetTrace_increment_request (index : Fin 5) (firstPoint secondPoint : Gaussian.Basic.Canonical)
    (firstInside : (inverseNeighborhood index).fibre.powerBox.Contains firstPoint)
    (secondInside : (inverseNeighborhood index).fibre.powerBox.Contains secondPoint)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let retained := inverseNeighborhood index
  let first := retained.fibre.powerCoordinate ⟨3, by decide⟩ firstPoint firstInside
  let second := retained.fibre.powerCoordinate ⟨3, by decide⟩ secondPoint secondInside
  (Inverse.Neighborhood.trace_increment_equivalent first second).compare leftStart rightStart target positive

/-- Original cubic inverse coordinates construct certificates at their displayed target increment exactly. -/
private def targetJet (index : Fin 5) (firstPoint secondPoint : Gaussian.Basic.Canonical)
    (firstInside : (inverseNeighborhood index).fibre.powerBox.Contains firstPoint)
    (secondInside : (inverseNeighborhood index).fibre.powerBox.Contains secondPoint) :=
  let retained := inverseNeighborhood index
  let first := retained.fibre.powerCoordinate ⟨3, by decide⟩ firstPoint firstInside
  let second := retained.fibre.powerCoordinate ⟨3, by decide⟩ secondPoint secondInside
  Inverse.Neighborhood.TargetJet.ofCoordinates first second

/-- The exact target-increment inverse trace pays the complete finite request contract. -/
private theorem targetJet_request_contract (index : Fin 5) (firstPoint secondPoint : Gaussian.Basic.Canonical)
    (firstInside : (inverseNeighborhood index).fibre.powerBox.Contains firstPoint)
    (secondInside : (inverseNeighborhood index).fibre.powerBox.Contains secondPoint)
    (current : Nat) (target : Fraction.Rational) (positive : 0 < target) (count : Nat) :
    Quadratic.Trace.RequestContract
      (targetJet index firstPoint secondPoint firstInside secondInside).trace current target positive count :=
  (targetJet index firstPoint secondPoint firstInside secondInside).trace.bitstream_and_quadratic_law
    current target positive count

/-- Every exact target-increment certificate consumes the same original neighborhood factor. -/
private theorem targetJet_factor (index : Fin 5) (firstPoint secondPoint : Gaussian.Basic.Canonical)
    (firstInside : (inverseNeighborhood index).fibre.powerBox.Contains firstPoint)
    (secondInside : (inverseNeighborhood index).fibre.powerBox.Contains secondPoint) (stage : Nat) :
    ((targetJet index firstPoint secondPoint firstInside secondInside).trace.certificate stage).factor =
      (inverseNeighborhood index).targetFactor :=
  ((targetJet index firstPoint secondPoint firstInside secondInside).trace_factor stage).trans
    (targetJet index firstPoint secondPoint firstInside secondInside).factor_eq

/-- Coincident displayed targets construct zero-increment jets from the original sample identities. -/
private def coincidentTargetJet (index : Fin 5) (point : Gaussian.Basic.Canonical)
    (firstInside secondInside : (inverseNeighborhood index).fibre.powerBox.Contains point) :=
  let retained := inverseNeighborhood index
  let first := retained.fibre.powerCoordinate ⟨3, by decide⟩ point firstInside
  let second := retained.fibre.powerCoordinate ⟨3, by decide⟩ point secondInside
  Inverse.Neighborhood.TargetJet.ofCoincident first second (Gaussian.Basic.sub_self _)

/-- A zero-increment inverse jet pays all finite requests without a positive-difference search. -/
private theorem coincidentTargetJet_request (index : Fin 5) (point : Gaussian.Basic.Canonical)
    (firstInside secondInside : (inverseNeighborhood index).fibre.powerBox.Contains point)
    (current : Nat) (target : Fraction.Rational) (positive : 0 < target) (count : Nat) :
    Quadratic.Trace.RequestContract
      (coincidentTargetJet index point firstInside secondInside).trace current target positive count :=
  (coincidentTargetJet index point firstInside secondInside).trace.bitstream_and_quadratic_law
    current target positive count

/-- Every positive sheet power composes with the retained inverse using the exact displayed coordinate increment. -/
private def powerJet (index : Fin 5) (sheets : Nat.Positive.RootDegree)
    (firstPoint secondPoint : Gaussian.Basic.Canonical)
    (firstInside : (inverseNeighborhood index).fibre.powerBox.Contains firstPoint)
    (secondInside : (inverseNeighborhood index).fibre.powerBox.Contains secondPoint) :=
  let retained := inverseNeighborhood index
  let first := retained.fibre.powerCoordinate sheets firstPoint firstInside
  let second := retained.fibre.powerCoordinate sheets secondPoint secondInside
  Inverse.Neighborhood.PowerJet.ofCoordinates (firstInside := firstInside) (secondInside := secondInside)
    first second

/-- Arbitrary positive-power branch jets satisfy all finite radius, quadratic and word-extension requests. -/
private theorem powerJet_request_contract (index : Fin 5) (sheets : Nat.Positive.RootDegree)
    (firstPoint secondPoint : Gaussian.Basic.Canonical)
    (firstInside : (inverseNeighborhood index).fibre.powerBox.Contains firstPoint)
    (secondInside : (inverseNeighborhood index).fibre.powerBox.Contains secondPoint)
    (current : Nat) (target : Fraction.Rational) (positive : 0 < target) (count : Nat) :
    Quadratic.Trace.RequestContract
      (powerJet index sheets firstPoint secondPoint firstInside secondInside).trace current target positive count :=
  (powerJet index sheets firstPoint secondPoint firstInside secondInside).trace.bitstream_and_quadratic_law
    current target positive count

/-- Double-cover power jets use the same shared arbitrary-positive-power constructor. -/
private theorem squarePowerJet_request (index : Fin 5) (firstPoint secondPoint : Gaussian.Basic.Canonical)
    (firstInside : (inverseNeighborhood index).fibre.powerBox.Contains firstPoint)
    (secondInside : (inverseNeighborhood index).fibre.powerBox.Contains secondPoint)
    (current : Nat) (target : Fraction.Rational) (positive : 0 < target) (count : Nat) :
    Quadratic.Trace.RequestContract
      (powerJet index ⟨2, by decide⟩ firstPoint secondPoint firstInside secondInside).trace
      current target positive count :=
  powerJet_request_contract index ⟨2, by decide⟩ firstPoint secondPoint firstInside secondInside
    current target positive count

/-- Three-sheet power jets use the same shared arbitrary-positive-power constructor. -/
private theorem cubicPowerJet_request (index : Fin 5) (firstPoint secondPoint : Gaussian.Basic.Canonical)
    (firstInside : (inverseNeighborhood index).fibre.powerBox.Contains firstPoint)
    (secondInside : (inverseNeighborhood index).fibre.powerBox.Contains secondPoint)
    (current : Nat) (target : Fraction.Rational) (positive : 0 < target) (count : Nat) :
    Quadratic.Trace.RequestContract
      (powerJet index ⟨3, by decide⟩ firstPoint secondPoint firstInside secondInside).trace
      current target positive count :=
  powerJet_request_contract index ⟨3, by decide⟩ firstPoint secondPoint firstInside secondInside
    current target positive count

/-- Composed power-jet output requests compare against the same original coordinate cache. -/
private def powerJet_output_request (index : Fin 5) (sheets : Nat.Positive.RootDegree)
    (firstPoint secondPoint : Gaussian.Basic.Canonical)
    (firstInside : (inverseNeighborhood index).fibre.powerBox.Contains firstPoint)
    (secondInside : (inverseNeighborhood index).fibre.powerBox.Contains secondPoint)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  (powerJet index sheets firstPoint secondPoint firstInside secondInside).trace_output_equivalent.compare
    leftStart rightStart target positive

/-- A varying finite-request target constructs an actual inverse on the same retained quintic branch occurrence. -/
private def progressiveInverse (index : Fin 5) (input : Geometric.GeometricApproximation)
    (inside : ∀ stage, (inverseNeighborhood index).fibre.box.Contains (input.sample stage)) :=
  Inverse.Neighborhood.CoordinateSamples.ofInput (inverseNeighborhood index) input inside

/-- Every actual progressive inverse reading remains inside its original quintic branch occurrence. -/
private theorem progressiveInverse_retains_owner (index : Fin 5) (input : Geometric.GeometricApproximation)
    (inside : ∀ stage, (inverseNeighborhood index).fibre.box.Contains (input.sample stage)) (stage : Nat) :
    (owners.owner index).box.Contains ((progressiveInverse index input inside).geometric.sample stage) :=
  (inverseNeighborhood index).state.refinesAmbient.contains
    (progressiveInverse index input inside stage).reading_inside

/-- The original quintic polynomial at the actual inverse name compares to the same retained target stream. -/
private def progressiveInverse_equation_request (index : Fin 5) (input : Geometric.GeometricApproximation)
    (inside : ∀ stage, (inverseNeighborhood index).fibre.box.Contains (input.sample stage))
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  (progressiveInverse index input inside).equation.compare leftStart rightStart target positive

/-- Constant-stream inversion preserves the exact original prepared coordinate cache and its operational root name. -/
private def constantInverse_equivalent_request (index : Fin 5) (point : Gaussian.Basic.Canonical)
    (inside : (inverseNeighborhood index).fibre.box.Contains point)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let coordinate := (inverseNeighborhood index).fibre.coordinate point inside
  (Inverse.Neighborhood.CoordinateSamples.ofCoordinate_equivalent coordinate).compare
    leftStart rightStart target positive

/-- The constant-stream inverse's requested stage consumes the exact same original coordinate input cache. -/
private theorem constantInverse_retains_cache (index : Fin 5) (point : Gaussian.Basic.Canonical)
    (inside : (inverseNeighborhood index).fibre.box.Contains point) (stage : Nat) :
    let coordinate := (inverseNeighborhood index).fibre.coordinate point inside
    let samples := Inverse.Neighborhood.CoordinateSamples.ofCoordinate coordinate
    (samples stage).1.input = coordinate.input := rfl

/-- Cofinal reindexing of the actual target stream preserves its original local inverse name and source occurrence. -/
private def progressiveInverse_tail_request (index : Fin 5) (input : Geometric.GeometricApproximation)
    (inside : ∀ stage, (inverseNeighborhood index).fibre.box.Contains (input.sample stage)) (floor : Nat)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let first := progressiveInverse index input inside
  let second := progressiveInverse index (input.tail floor) (fun stage => inside (max floor stage))
  (Inverse.Neighborhood.CoordinateSamples.equivalent_of_inputs first second
    (input.tail_equivalent floor)).compare leftStart rightStart target positive

end TestPurelib.RootIsolation.PolynomialFibres
