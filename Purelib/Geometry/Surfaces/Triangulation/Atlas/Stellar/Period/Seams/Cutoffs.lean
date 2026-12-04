module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Seams.Prepare
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Seams.Transport
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Automatic signed seam cutoffs on the original chart pair -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.FacePeriodPreparation

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces (PeriodSamples)
open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Polygon

universe u

variable {rootVertices rootFaces vertices faces depth : Nat} {Ambient : Type u}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient (fun _ => Field)}
  {mesh : Mesh original charts vertices faces}
  {prepared : mesh.FacePeriodPreparation depth} {ready : ∀ face, prepared.ReadyAt face}
  {edge : Fin mesh.owner.internalEdges.length}
  {forward : mesh.SeamChange edge false} {backward : mesh.SeamChange edge true}

set_option genInjectivity false in
/-- The original seam's two real side bounds and regular oppositely directed clocks. -/
public structure SeamBounds (prepared : mesh.FacePeriodPreparation depth) (ready : ∀ face, prepared.ReadyAt face)
    (edge : Fin mesh.owner.internalEdges.length) (forward : mesh.SeamChange edge false)
    (backward : mesh.SeamChange edge true) where
  /-- The first original directed side's metric and uniform bounds. -/
  source : SideBounds prepared ready (mesh.surface.incidence.internalCornerPair edge).1
  /-- The second original directed side's metric and uniform bounds. -/
  target : SideBounds prepared ready (mesh.surface.incidence.internalCornerPair edge).2
  /-- The checked forward rational clock on the original edge. -/
  clock : mesh.SeamClockRates edge false forward
  /-- The same check in the opposite direction at the other original edge. -/
  inverse : mesh.SeamClockRates edge true backward
  /-- The actual original seam Jacobian is positive throughout the unit clock. -/
  oriented : ∀ time, 0 ≤ time → time ≤ 1 → 0 < mesh.seamJacobianAt edge false forward time

set_option genInjectivity false in
/-- Check the orientation of one actual original seam before selecting error depths. -/
public inductive SeamOutcome (prepared : mesh.FacePeriodPreparation depth) (ready : ∀ face, prepared.ReadyAt face)
    (edge : Fin mesh.owner.internalEdges.length) (forward : mesh.SeamChange edge false)
    (backward : mesh.SeamChange edge true) where
  /-- The orientation is checked, with the original side and clock bounds deferred until requested. -/
  | ready (bounds : Thunk (SeamBounds prepared ready edge forward backward))
  /-- The original submitted transition violates positivity at its own starting endpoint. -/
  | orientation (sample : Rational) (original : sample = mesh.seamJacobianAt edge false forward 0)
      (nonpositive : sample ≤ 0)

/-- Check the exact original starting orientation and retain the deferred quantitative seam bounds.

The original side and clock bounds are shared by the later cutoff calculation.
Their proofs still justify positivity on the entire original seam.
-/
@[noinline] public def prepareSeamBounds (admissions : Thunk (BoundaryAdmissions prepared ready))
    (edge : Fin mesh.owner.internalEdges.length) (forward : mesh.SeamChange edge false)
    (backward : mesh.SeamChange edge true)
    (pullback : Field.Pullback (charts.observed (mesh.seamChart edge true)) (RationalMap.Expressions.ofMap forward.val))
    (identities : Field.CoefficientIdentities (charts.observed (mesh.seamChart edge false)) pullback.source) :
    SeamOutcome prepared ready edge forward backward := by
  let sample := mesh.seamJacobianAt edge false forward 0
  if sign : 0 < sample then
    refine .ready (Thunk.mk fun _ => ?_)
    let pair := mesh.surface.incidence.internalCornerPair edge
    let source := sideBounds admissions.get pair.1
    let target := sideBounds admissions.get pair.2
    let band := source.band target
    have positive : ∀ time, 0 ≤ time → time ≤ 1 → 0 < mesh.seamJacobianAt edge false forward time := by
      cases mesh.prepareSeamJacobian edge false forward source.admittedAt target.admittedAt pullback identities band
          (source.band_positive target) (source.first_inside target) (source.last_inside target) with
      | oriented _ _ _ proved => exact proved
      | nonpositive _ original obstruction =>
        have nonpositive : mesh.seamJacobianAt edge false forward 0 ≤ 0 := original ▸ obstruction
        exact (not_lt_of_ge nonpositive sign).elim
    exact ⟨source, target, mesh.prepareSeamClockRates edge false forward,
      mesh.prepareSeamClockRates edge true backward, positive⟩
  else
    exact .orientation sample rfl (Arithmetic.le_of_not_gt_direct sign)

namespace SeamBounds

/-- The original shared determinant-weight factor before the period grid's dyadic term. -/
private def periodFactor (saved : SeamBounds prepared ready edge forward backward) : Rational :=
  let band := saved.source.band saved.target
  2 * (1 + band.upper) * Quadrature.squareScale band band.lower

/-- The actual determinant-weight factor is nonnegative on the checked shared band. -/
private theorem periodFactor_nonnegative (saved : SeamBounds prepared ready edge forward backward) :
    0 ≤ saved.periodFactor := by
  let band := saved.source.band saved.target
  have one := saved.source.band_unit saved.target
  have upper : 0 ≤ band.upper := (by decide +kernel : (0 : Rational) ≤ 1).trans one.2
  have outer : 0 ≤ 1 + band.upper :=
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) upper).le
  exact Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) outer)
    (Quadrature.squareScale_nonnegative band (saved.source.band_positive saved.target) le_rfl)

/-- The two sides' native reference and rational clock remainder coefficient. -/
private def clockFactor (saved : SeamBounds prepared ready edge forward backward) : Rational :=
  Reading.seamNativeRate saved.clock.2.remainder saved.clock.2.slope
    saved.source.geodesic.weighted.value saved.source.geodesic.weighted.slope
    saved.target.geodesic.weighted.value saved.target.geodesic.weighted.slope

/-- Every contribution to the original native error coefficient is nonnegative. -/
private theorem clockFactor_nonnegative (saved : SeamBounds prepared ready edge forward backward) :
    0 ≤ saved.clockFactor := by
  let first := saved.source.geodesic
  let last := saved.target.geodesic
  have addNonnegative {first last : Rational} (firstPaid : 0 ≤ first) (lastPaid : 0 ≤ last) :
      0 ≤ first + last := by
    have paid := Arithmetic.add_le_add_direct firstPaid lastPaid
    have zero : (0 : Rational) + 0 = 0 := by decide +kernel
    rw [zero] at paid
    exact paid
  have one : (0 : Rational) ≤ 2 * saved.clock.2.slope + 1 :=
    (Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Arithmetic.mul_nonneg_direct (by decide +kernel) saved.clock.2.slopeNonnegative) (by decide +kernel)).le
  have initial := Arithmetic.mul_nonneg_direct saved.clock.2.remainderNonnegative last.magnitudeNonnegative
  have tags := Arithmetic.mul_nonneg_direct last.slopeNonnegative one
  have firstSide := Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2)
    (addNonnegative first.magnitudeNonnegative first.slopeNonnegative)
  have lastSide := Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2)
    (addNonnegative last.magnitudeNonnegative last.slopeNonnegative)
  exact addNonnegative (addNonnegative (addNonnegative initial tags)
    firstSide) lastSide

/-- Select the shared grid cutoffs that pay the original paired-edge allowance.

The previously admitted side metrics provide the exact coefficient and
determinant bounds. The actual retained clock programs pay the independent
reference tags. A positive shared period then normalizes both original
boundary observations.
-/
@[noinline] public def cutoffs (saved : SeamBounds prepared ready edge forward backward)
    (pullback : Field.Pullback (charts.observed (mesh.seamChart edge true)) (RationalMap.Expressions.ofMap forward.val))
    (identities : Field.CoefficientIdentities (charts.observed (mesh.seamChart edge false)) pullback.source)
    (request : Request) :
    ResidualCutoffs (fun {_ _} (reading : Reading prepared ready _ _) =>
      Fraction.abs (reading.samples.seamResidual (mesh.surface.incidence.internalCornerPair edge)) ≤
        PeriodSamples.localAllowance mesh.surface request) := by
  let pair := mesh.surface.incidence.internalCornerPair edge
  let radius := PeriodSamples.localAllowance mesh.surface request
  let periodRate := saved.periodFactor * saved.source.geodesic.coefficientUpper
  refine ResidualCutoffs.ofDyadicEnvelope (fun reading => reading.samples.seamResidual pair)
    radius periodRate (fun _ => saved.clockFactor) (PeriodSamples.localAllowance_positive mesh.surface request)
    (Arithmetic.mul_nonneg_direct saved.periodFactor_nonnegative saved.source.geodesic.coefficientNonnegative)
    (fun _ => saved.clockFactor_nonnegative) ?_
  intro grid clock reading
  let firstSource := (prepared.sources pair.1.face (ready pair.1.face)).2
  let lastSource := (prepared.sources pair.2.face (ready pair.2.face)).2
  let band := saved.source.band saved.target
  let coefficientError := (1 / 2 : Rational) ^ grid.depth * periodRate
  have periodWeight : 0 ≤ (1 / 2 : Rational) ^ grid.depth * saved.periodFactor :=
    Arithmetic.mul_nonneg_direct (Arithmetic.pow_nonneg_direct (by decide +kernel) _) saved.periodFactor_nonnegative
  refine reading.seamResidual_error saved.clock saved.inverse saved.source.geodesic saved.target.geodesic
    coefficientError ?_
  intro time inside
  have mates := mesh.surface.incidence.mate_internal_corner edge false
  have other := mesh.clock_bounds pair.1 pair.2 mates time inside.1 inside.2
  let wrapped := mesh.clock pair.1 time
  have speed := mesh.seamClock_derivative_ne_zero saved.clock saved.inverse time inside
  have actual := mesh.seamCoefficient_error pullback identities firstSource.connection lastSource.connection inside
    (saved.source.admittedAt time inside.1 inside.2) (saved.target.admittedAt wrapped other.1 other.2)
    speed (saved.oriented time inside.1 inside.2) grid band
    (saved.source.band_positive saved.target) (saved.source.band_unit saved.target)
    (saved.source.first_inside saved.target time inside.1 inside.2)
    (saved.source.last_inside saved.target wrapped other.1 other.2)
  have raw := saved.source.geodesic.coefficient_le time inside.1 inside.2
  have scale :
      2 * (1 + band.upper) * ((1 / 2 : Rational) ^ grid.depth * Quadrature.squareScale band band.lower) =
        (1 / 2 : Rational) ^ grid.depth * saved.periodFactor := by
    unfold periodFactor
    ring1
  dsimp only at actual
  rw [scale] at actual
  exact actual.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct raw periodWeight).trans_eq
    (by unfold coefficientError periodRate; ring1))

end SeamBounds

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.FacePeriodPreparation
