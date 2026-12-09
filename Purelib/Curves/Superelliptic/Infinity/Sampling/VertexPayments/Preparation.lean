module

public import Purelib.Curves.Superelliptic.Infinity.Sampling.VertexPayments
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ComponentAgreement
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Normalization
import Purelib.Curves.Superelliptic.Infinity.Sampling.BranchPayments
import Purelib.Curves.Superelliptic.Infinity.Sampling.Payments
import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation

/-!
# Preparation of the original boundary vertex payments

The actual source and target point entries each supply one normalization
payment. The retained branch law then compares their adjacent ordered pairs.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Power.Bounds
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Approximation.Rational.Geometric
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources

namespace ComponentSampling

variable (curve prepared charts rows retained)

/-- Read the same retained point payment through its original normalization-comparison type.

This transport changes only the exact type view. The stored comparison,
programs, selected clocks and tolerance remain the supplied values.
-/
private def PointPayment.normalization
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    {saved : BoundaryGrid retained neighborhoods higher movementStart}
    {extra : Option (List Rational)} {payment : OuterRadius retained extra}
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {initial : Nat}
    {powers : LeadingPowers charts}
    (movement : PowerPayments powers movementStart)
    (sampling : ComponentSampling saved powers source coordinates sheet initial)
    {requested : Nat} {endpoint : Subdivision.Endpoint}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (paid : PointPayment movement sampling entry) :
    ComponentPoint.NormalizationComparison sampling movement entry := paid

/-- Materialize the original component payments from one retained branch and point word.

The supplied sampling, target word, endpoint points and entries are actual
values. A separating branch prepares the source payment, all target
payments and then the ordered adjacent pairs, using its original internal
component law. The genuine singleton branch retains its unit payload.
-/
public def prepareVertexPayments
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (radius : ParameterRadius retained movementStart)
    (branch : BranchPayments retained radius)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (requested floor : Nat)
    (sampling : BranchSampling (saved := saved) (source := source)
      (coordinates := coordinates) (sheet := sheet) radius branch floor)
    (targets : PaidWord radius branch floor sampling)
    (endpoints : Endpoints (requested := requested) radius)
    (entries : VertexEntries radius branch floor sampling targets endpoints) :
    VertexPayments radius branch floor sampling targets endpoints entries := by
  let left : Subdivision.Endpoint := ⟨0, by constructor <;> decide⟩
  cases radius with
  | inl seed =>
    cases branch with
    | inl _singleton => exact PUnit.unit
    | inr reciprocal =>
      let powers := reciprocal.2.1
      let movement := reciprocal.2.2
      let firstPayment := ComponentSampling.preparePointPayment movement sampling endpoints.1
      let pointPayments := ComponentSampling.preparePointPayments movement sampling targets.val entries.val
      let pairs := ComponentSampling.preparePairs movement sampling
        (fun step first last firstPayment lastPayment =>
          ComponentPoint.component_eq_original curve prepared charts saved reciprocal.1 powers.val powers.property
            movement seed.val.2 sampling step first last
            (PointPayment.normalization movement sampling first firstPayment)
            (PointPayment.normalization movement sampling last lastPayment))
        left endpoints.1 firstPayment targets.val entries.val pointPayments
        (ComponentSampling.targetWordWithin sampling targets)
      exact ⟨firstPayment, pointPayments, pairs⟩
  | inr aligned =>
    let firstPayment := ComponentSampling.preparePointPayment aligned.movement sampling endpoints.1
    let pointPayments := ComponentSampling.preparePointPayments aligned.movement sampling targets.val entries.val
    let pairs := ComponentSampling.preparePairs aligned.movement sampling
      (fun step first last firstPayment lastPayment =>
        ComponentPoint.component_eq curve prepared charts saved aligned.powers
          (additional := aligned.additional) aligned.movement
          aligned.radius sampling step first last
          (PointPayment.normalization aligned.movement sampling first firstPayment)
          (PointPayment.normalization aligned.movement sampling last lastPayment))
      left endpoints.1 firstPayment targets.val entries.val pointPayments
      (ComponentSampling.targetWordWithin sampling targets)
    exact ⟨firstPayment, pointPayments, pairs⟩

end ComponentSampling

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
