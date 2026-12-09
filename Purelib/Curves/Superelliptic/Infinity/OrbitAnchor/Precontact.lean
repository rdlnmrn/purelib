module

public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.PaidSample
import Purelib.Riemann.Readings.PreparedObservationNeighborhoods
import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.Preparation
public import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection.Readings
public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.FramePayments
import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames.Selection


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

/-- Keep the original loop and anchored correspondence, with the same orbit inputs and separation.

The result retains the materialized unit preparation and the actual anchor.
Its laws identify the original supplied source, bank, polynomial and site.
-/
@[expose] public def OrbitFrameAnchor.PreparedAnchor (input : CoprimeCurve sheets) (sheet : Fin sheets)
    (actual : Loop.Prepared input.rootDegree input.sheetsAtLeastTwo)
    (source : {value : input.toCurve.InfinityNeighborhood //
      value = input.toCurve.infinityNeighborhoods sheet})
    (bank : {value : Track.Neighborhood.Coordinates (input.toCurve.infinityNeighborhoods sheet).2.2 //
      value = input.toCurve.infinityInverseCoordinates sheet})
    (polynomial : {value : CoefficientPolynomial //
      value = input.toCurve.infinityPolynomial input.toCurve.infinityBasePower})
    (site : {value : ObservationNeighborhood (input.toCurve.infinityPolynomial input.toCurve.infinityBasePower) 0 //
      value = input.toCurve.infinityObservation})
    (floor : Rational) : Type _ :=
  (unitPreparation : PhaseOwners.Preparation actual.phase.phase.selected) ×
  {anchored : {value : OwnerCorrespondence.Anchored input sheet // value.val.loop = actual} //
    anchored.val.val.source = source ∧ anchored.val.val.inverseBank = bank ∧
    anchored.val.val.polynomial = polynomial ∧ anchored.val.val.observation = site ∧
    HEq anchored.val.val.unitPreparation unitPreparation ∧ 2 * anchored.val.val.point.re ^ 2 < floor}

universe u v w

/-- Keep the certified midpoint, actual anchor and paid observation at their original indices. -/
@[expose] public def OrbitFrameAnchor.PrecontactData
    (Middle : Type u) (Owner : Type v) (Sample : Middle → Owner → Type w) : Type (max u (max v w)) :=
  (middle : Middle) × (owner : Owner) × Sample middle owner

/-- The actual midpoint, anchored loop and paid sample of the original clocked selection. -/
@[expose] public def OrbitFrameAnchor.Precontact (input : CoprimeCurve sheets) (sheet : Fin sheets)
    (products : RootProducts input.toCurve) (coordinates : ComponentCoordinates products)
    {coefficients : GaussianVector input.toCurve.differentialDimension}
    (polynomials : input.toCurve.RowPolynomials coefficients) (reciprocalStart : Nat)
    (reciprocals : ReciprocalPreparation coordinates polynomials reciprocalStart)
    (neighborhoodBank : Neighborhoods input.toCurve) (higherDegree : 1 < input.toCurve.polynomial.natDegree)
    (movementFloor sourceFloor frameRequest samplerStart bankStart comparisonStart : Nat)
    (index : Fin input.toCurve.rootDegree.value)
    (ready : OrbitFrameAnchor.FramePayments input sheet products coordinates polynomials reciprocalStart
      reciprocals neighborhoodBank higherDegree movementFloor sourceFloor frameRequest)
    (clocked : OrbitFrameAnchor.ClockedSelection ready.2 sheet index samplerStart bankStart comparisonStart) : Type _ :=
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
  let orbitBox := Deck.Orbit.box actual.phase.phase.selected sheet
  let bankBox := orbitFrame.2.1.val.box
  OrbitFrameAnchor.PrecontactData
    {value : Box // frame.1.payment.box.StrictInterior value ∧ value.StrictInterior orbitBox}
    (OrbitFrameAnchor.PreparedAnchor input sheet actual orbitFrame.1 orbitFrame.2.1
      orbitFrame.2.2.1 orbitFrame.2.2.2.1 floor)
    (fun middle owner => OrbitFrameAnchor.PaidSample target sampler selected floorIndex bankStart
      orbitBox bankBox middle owner.2.val.val.val.point.re)

end Radial

end SourcePayments

end SourceQCommonBottom

end JointHomotopy

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
