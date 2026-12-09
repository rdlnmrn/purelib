module

public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.Precontact
import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.PaidSample
import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.Midpoint
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Riemann.Readings.PreparedObservationNeighborhoods
import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.Preparation
import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection.Readings
import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.FramePayments
import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames.Selection


import Purelib.Data.Rat.Bounds.AccuracyRadius
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box

import Purelib.Curves.Superelliptic.Infinity.Boundary
import Purelib.Curves.Superelliptic.Charts.Infinity.ComponentSeam
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Intervals
import Purelib.Curves.Superelliptic.Ramification
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Data.Nat.Positive
import Purelib.Data.Nat.Order

open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation.OuterRadius
open Purelib.Polynomial
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop

/-!
# Finite component payments on original signed boundary sources

Supplied point observations and their actual finite requests pay equality
of component keys through the same aligned isolation. The singleton case
uses the original one-component law. An ordered point/payment bank reuses
saved endpoint matchings, prepares interior points once and forwards each
point's retained request to its two incident dyadic edges. Native-position
continuation, reciprocal continuation and global period coverage remain separate.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius.ReciprocalInputs

open Purelib
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Gaussian.Power.Bounds
open Purelib.Geometry.Rational
open Purelib.Riemann.RootContinuation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound denseLipschitzBound_pos)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates (Progressive)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power (Frame)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison (PowerRealization)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent Comparison)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

open SourceComponentSampling (BranchPayments)

section JointHomotopy

open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources

section SourceQCommonBottom

open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation
open Purelib.Curves.Superelliptic.Charts.Infinity.Attachment (OwnerCorrespondence)
open Purelib.Curves.Superelliptic.Charts.Infinity.Deck.Orbit (PhaseOwners)
open Purelib.Data.Rat.Bounds.AccuracyRadius (boundedAccuracyRadius boundedAccuracyRadius_pos
  boundedAccuracyRadius_lt two_mul_boundedAccuracyRadius_sq_lt)

open SourceOccurrences (ReciprocalReflection)
open SourceOccurrences.ReciprocalChordSampling (HomotopyPayment)

namespace SourcePayments

namespace Radial

variable {sheets : Nat}

open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.Data.Nat.Coprime.Basic (CoprimeCertificate)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product

open Purelib.RootIsolation.Power
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods (ObservationNeighborhood)

/-- The actual retained orbit anchor is strictly positive. -/
private theorem OrbitFrameAnchor.anchor_positive (input : CoprimeCurve sheets) (sheet : Fin sheets)
    (actual : Loop.Prepared input.rootDegree input.sheetsAtLeastTwo)
    (source : {value : input.toCurve.InfinityNeighborhood //
      value = input.toCurve.infinityNeighborhoods sheet})
    (bank : {value : Track.Neighborhood.Coordinates (input.toCurve.infinityNeighborhoods sheet).2.2 //
      value = input.toCurve.infinityInverseCoordinates sheet})
    (polynomial : {value : CoefficientPolynomial //
      value = input.toCurve.infinityPolynomial input.toCurve.infinityBasePower})
    (site : {value : ObservationNeighborhood (input.toCurve.infinityPolynomial input.toCurve.infinityBasePower) 0 //
      value = input.toCurve.infinityObservation})
    (floor : Rational)
    (owner : OrbitFrameAnchor.PreparedAnchor input sheet actual source bank polynomial site floor) :
    0 < owner.2.val.val.val.point.re := owner.2.val.val.property.2.1

/-- The actual retained orbit anchor satisfies the original paid sample floor. -/
private theorem OrbitFrameAnchor.anchor_small (input : CoprimeCurve sheets) (sheet : Fin sheets)
    (actual : Loop.Prepared input.rootDegree input.sheetsAtLeastTwo)
    (source : {value : input.toCurve.InfinityNeighborhood //
      value = input.toCurve.infinityNeighborhoods sheet})
    (bank : {value : Track.Neighborhood.Coordinates (input.toCurve.infinityNeighborhoods sheet).2.2 //
      value = input.toCurve.infinityInverseCoordinates sheet})
    (polynomial : {value : CoefficientPolynomial //
      value = input.toCurve.infinityPolynomial input.toCurve.infinityBasePower})
    (site : {value : ObservationNeighborhood (input.toCurve.infinityPolynomial input.toCurve.infinityBasePower) 0 //
      value = input.toCurve.infinityObservation})
    (floor : Rational)
    (owner : OrbitFrameAnchor.PreparedAnchor input sheet actual source bank polynomial site floor) :
    2 * owner.2.val.val.val.point.re ^ 2 < floor := owner.2.property.2.2.2.2.2

set_option cleanup.letToHave false in
/-- Prepare the shared real-axis anchor below the paid floor on the same retained orbit.

The selected source and all of its original chart inputs are supplied as
values. Every retained readback refers to the same prepared correspondence.
-/
private def prepareOrbitFrameAnchorOwner (input : CoprimeCurve sheets) (sheet : Fin sheets)
    (actual : Loop.Prepared input.rootDegree input.sheetsAtLeastTwo)
    (source : {value : input.toCurve.InfinityNeighborhood //
      value = input.toCurve.infinityNeighborhoods sheet})
    (bank : {value : Track.Neighborhood.Coordinates (input.toCurve.infinityNeighborhoods sheet).2.2 //
      value = input.toCurve.infinityInverseCoordinates sheet})
    (polynomial : {value : CoefficientPolynomial //
      value = input.toCurve.infinityPolynomial input.toCurve.infinityBasePower})
    (site : {value : ObservationNeighborhood (input.toCurve.infinityPolynomial input.toCurve.infinityBasePower) 0 //
      value = input.toCurve.infinityObservation})
    (factor : {value : GeometricApproximation // value = actual.phase.phase.selected.geometric})
    (orbit : {value : Rational // value = Deck.Orbit.radius actual.phase.phase.selected sheet})
    (floor : Rational) (floorPositive : 0 < floor) :
    OrbitFrameAnchor.PreparedAnchor input sheet actual source bank polynomial site floor := by
  have orbitPositive : 0 < orbit.val := Eq.mpr
    (congrArg (fun value : Rational => 0 < value) orbit.property)
    (Deck.Orbit.radius_positive actual.phase.phase.selected sheet)
  let position := boundedAccuracyRadius orbit.val floor
  have positive : 0 < position := boundedAccuracyRadius_pos orbitPositive floorPositive
  have small : position < orbit.val := boundedAccuracyRadius_lt orbitPositive
  let unitPreparation := PhaseOwners.prepareOfLoop actual
  let anchor := OwnerCorrespondence.ofLoopAt input sheet actual unitPreparation
    source bank polynomial site factor orbit position positive small
  have loopRead := OwnerCorrespondence.ofLoopAt_loop input sheet actual unitPreparation
    source bank polynomial site factor orbit position positive small
  have sourceRead := OwnerCorrespondence.ofLoopAt_source input sheet actual unitPreparation
    source bank polynomial site factor orbit position positive small
  have bankRead := OwnerCorrespondence.ofLoopAt_inverseBank input sheet actual unitPreparation
    source bank polynomial site factor orbit position positive small
  have polynomialRead := OwnerCorrespondence.ofLoopAt_polynomial input sheet actual unitPreparation
    source bank polynomial site factor orbit position positive small
  have observationRead := OwnerCorrespondence.ofLoopAt_observation input sheet actual unitPreparation
    source bank polynomial site factor orbit position positive small
  have unitRead := OwnerCorrespondence.ofLoopAt_unitPreparation input sheet actual unitPreparation
    source bank polynomial site factor orbit position positive small
  have pointRead := OwnerCorrespondence.ofLoopAt_point_re input sheet actual unitPreparation
    source bank polynomial site factor orbit position positive small
  have smallFloor : 2 * position ^ 2 < floor := two_mul_boundedAccuracyRadius_sq_lt orbitPositive floorPositive
  have anchorSmall : 2 * anchor.val.point.re ^ 2 < floor :=
    (congrArg (fun value : Rational => 2 * value ^ 2) pointRead).trans_lt smallFloor
  exact ⟨unitPreparation, ⟨anchor, loopRead⟩, sourceRead, bankRead, polynomialRead, observationRead,
    unitRead, anchorSmall⟩

/-- The retained original bank contains every point strictly inside the same orbit square. -/
private theorem OrbitFrameAnchor.bank_contains_orbit (input : CoprimeCurve sheets) (sheet : Fin sheets)
    (actual : Loop.Prepared input.rootDegree input.sheetsAtLeastTwo)
    (bank : {value : Track.Neighborhood.Coordinates (input.toCurve.infinityNeighborhoods sheet).2.2 //
      value = input.toCurve.infinityInverseCoordinates sheet}) :
    ∀ point, (Deck.Orbit.box actual.phase.phase.selected sheet).StrictContains point → bank.val.box.Contains point :=
  fun point inside =>
    Eq.mpr (congrArg (fun original => original.box.Contains point) bank.property)
      (Deck.Orbit.input_inside actual.phase.phase.selected sheet inside.contains)

set_option cleanup.letToHave false in
/-- Prepare the actual anchored and paid suffix of the original clocked selection.

The supplied frame, payments and selection stay the same original values.
The sample floor pays the separated point and certified contact on that tail.
-/
public def prepareOrbitFrameAnchorPrecontact (input : CoprimeCurve sheets) (sheet : Fin sheets)
    (products : RootProducts input.toCurve) (coordinates : ComponentCoordinates products)
    {coefficients : GaussianVector input.toCurve.differentialDimension}
    (polynomials : input.toCurve.RowPolynomials coefficients) (reciprocalStart : Nat)
    (reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart)
    (neighborhoodBank : Neighborhoods input.toCurve) (higherDegree : 1 < input.toCurve.polynomial.natDegree)
    (movementFloor sourceFloor frameRequest samplerStart bankStart comparisonStart : Nat)
    (index : Fin input.toCurve.rootDegree.value)
    (ready : OrbitFrameAnchor.FramePayments input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest)
    (clocked : OrbitFrameAnchor.ClockedSelection ready.2 sheet index samplerStart bankStart comparisonStart) :
    OrbitFrameAnchor.Precontact input sheet products coordinates polynomials reciprocalStart reciprocals
      neighborhoodBank higherDegree movementFloor sourceFloor frameRequest samplerStart bankStart comparisonStart
      index ready clocked := by
  let orbitFrame := ready.1
  let frame := OrbitFrameAnchor.frame input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbitFrame
  let payments := ready.2
  let actual := products.components.loop
  let lower := clocked.lower
  let cache := clocked.cache
  let normalization := clocked.normalization
  let selection := clocked.selection
  let target := anchorSelectionTarget payments sheet lower cache index normalization
    samplerStart bankStart selection
  let sampler := anchorSelectionSampler payments sheet lower cache index normalization
    samplerStart bankStart selection
  let selected := anchorSelectionWitness payments sheet lower cache index normalization
    samplerStart bankStart selection
  let floorIndex := anchorSelectionFloorIndex payments sheet lower cache index normalization
    samplerStart bankStart selection
  let floor := target.parameterFloor / 4
  let orbit : {value : Rational // value = Deck.Orbit.radius actual.phase.phase.selected sheet} :=
    orbitFrame.2.2.2.2.2.1
  let orbitBox := Deck.Orbit.box actual.phase.phase.selected sheet
  let middle := prepareOrbitFrameAnchorMiddle input sheet products coordinates polynomials reciprocalStart
    reciprocals neighborhoodBank higherDegree movementFloor frameRequest orbitFrame
  refine (fun (owner : OrbitFrameAnchor.PreparedAnchor input sheet actual orbitFrame.1 orbitFrame.2.1
    orbitFrame.2.2.1 orbitFrame.2.2.2.1 floor) => ?_)
    (prepareOrbitFrameAnchorOwner input sheet actual orbitFrame.1 orbitFrame.2.1
      orbitFrame.2.2.1 orbitFrame.2.2.2.1 orbitFrame.2.2.2.2.1 orbit floor
      (Purelib.Data.Rat.Bounds.Quarter.quarter_pos
        (anchorSelectionTarget ready.2 sheet clocked.lower clocked.cache index clocked.normalization
          samplerStart bankStart clocked.selection).parameterFloor_positive))
  let unitPreparation := owner.1
  let anchored := owner.2.val
  let anchor := anchored.val
  let bankBox := orbitFrame.2.1.val.box
  let sample := prepareOrbitFramePaidSample target sampler selected floorIndex bankStart orbitBox bankBox middle
    anchor.val.point.re floor (OrbitFrameAnchor.anchor_positive input sheet products.components.loop
      ready.1.1 ready.1.2.1 ready.1.2.2.1 ready.1.2.2.2.1
      ((anchorSelectionTarget ready.2 sheet clocked.lower clocked.cache index clocked.normalization
        samplerStart bankStart clocked.selection).parameterFloor / 4) owner)
    (OrbitFrameAnchor.bank_contains_orbit input sheet products.components.loop ready.1.2.1)
    (anchorSelectionFloor_lower ready.2 sheet clocked.lower clocked.cache index clocked.normalization
      samplerStart bankStart clocked.selection)
    (OrbitFrameAnchor.anchor_small input sheet products.components.loop
      ready.1.1 ready.1.2.1 ready.1.2.2.1 ready.1.2.2.2.1
      ((anchorSelectionTarget ready.2 sheet clocked.lower clocked.cache index clocked.normalization
        samplerStart bankStart clocked.selection).parameterFloor / 4) owner)
  exact ⟨middle, owner, sample⟩

end Radial

end SourcePayments

end SourceQCommonBottom

end JointHomotopy

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
