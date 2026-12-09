module

public import Purelib.Curves.Superelliptic.Infinity.Sampling.VertexPayments
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeSteps
import Purelib.Curves.Superelliptic.Infinity.Sampling.BranchPayments
import Purelib.Curves.Superelliptic.Infinity.Sampling.Payments
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointWord
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
import Purelib.Curves.Superelliptic.Infinity.Boundary.Grid
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Basic
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# Component equalities of a retained vertex word

The ordered adjacent comparisons identify each stored point with its
original anchor. A singleton seed supplies the same equalities from its
retained one-component certificate.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace ComponentSampling

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat}

/-- Original adjacent component payments identify every point with the retained source component. -/
private theorem pairWordComponents
    {extra : Option (List Rational)} {payment : OuterRadius retained extra}
    {powers : LeadingPowers charts} {movement : PowerPayments powers movementStart}
    (sampling : ComponentSampling saved powers source coordinates sheet initial)
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩) :
    (current : Subdivision.Endpoint) →
    (entry : ComponentPoint saved payment source coordinates sheet requested current) →
    (targets : List Subdivision.Endpoint) →
    (entries : PointEntries (payment := payment) (requested := requested) targets) →
    PairEntries movement sampling current entry targets entries → entry.component = anchor.component →
    ComponentPoint.WordComponents anchor current entry targets entries
  | _current, _entry, [], _entries, _pairs, same => same
  | _current, _entry, next :: remaining, entries, pairs, same =>
      ⟨same, pairWordComponents sampling anchor next entries.1 remaining entries.2 pairs.2
        (pairs.1.property.symm.trans same)⟩

/-- Actual branch payments derive every component premise for the same stored q word.

A genuine singleton seed uses its original one-component certificate.
The reciprocal and aligned cases consume their already materialized
adjacent comparisons. No branch assumes native-index continuation or
candidate-Y containment.
-/
theorem vertexWordComponents
    (radius : ParameterRadius retained movementStart)
    (branch : BranchPayments retained radius) (floor : Nat)
    (sampling : BranchSampling (saved := saved) (source := source)
      (coordinates := coordinates) (sheet := sheet) radius branch floor)
    (targets : PaidWord radius branch floor sampling) (endpoints : Endpoints (requested := requested) radius)
    (entries : VertexEntries radius branch floor sampling targets endpoints)
    (payments : VertexPayments radius branch floor sampling targets endpoints entries) :
    ComponentPoint.WordComponents endpoints.1 ⟨0, by constructor <;> decide⟩ endpoints.1 targets.val entries.val := by
  cases radius with
  | inl seed =>
    cases branch with
    | inl singleton =>
      let rec each : (current : Subdivision.Endpoint) →
          (entry : ComponentPoint saved seed.val.2 source coordinates sheet requested current) →
          (word : List Subdivision.Endpoint) →
          (points : ComponentPoint.WordEntries (saved := saved) (payment := seed.val.2) (source := source)
            (coordinates := coordinates) (sheet := sheet) (requested := requested) word) →
          ComponentPoint.WordComponents endpoints.1 current entry word points
        | _current, entry, [], _points =>
            prepared.components.component_eq_of_ramification_one singleton.down entry.component endpoints.1.component
        | _current, entry, next :: remaining, points =>
            ⟨prepared.components.component_eq_of_ramification_one singleton.down entry.component endpoints.1.component,
              each next points.1 remaining points.2⟩
      exact each ⟨0, by constructor <;> decide⟩ endpoints.1 targets.val entries.val
    | inr _reciprocal =>
      exact pairWordComponents sampling endpoints.1 ⟨0, by constructor <;> decide⟩ endpoints.1
        targets.val entries.val payments.2.2 rfl
  | inr _aligned =>
    exact pairWordComponents sampling endpoints.1 ⟨0, by constructor <;> decide⟩ endpoints.1
      targets.val entries.val payments.2.2 rfl

end ComponentSampling
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
