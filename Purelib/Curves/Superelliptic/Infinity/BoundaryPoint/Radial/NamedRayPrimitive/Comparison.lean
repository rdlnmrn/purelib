module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.NamedRay.Primitive
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Named.Domain
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Riemann.Branches.ClearSheetContinuation

/-! # Independent restaging of the original signed rim-to-ray primitive increment -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint.NamedRayPrimitiveStage

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors
  (Occurrence)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_symm)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Integration
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {widths : Option (List Rational)} {payment : OuterRadius retained widths}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}
  {entry : ComponentPoint saved payment source coordinates sheet requested endpoint}

/-- Bound the change of a directed primitive increment at two independently retained stages.

Both observations sample the same signed rim and its named radial
parameter. The actual selected Model indices remain independent from
both endpoint stages. The original Model comparison pays its two Model
tails, and the right Model's own slope pays the two endpoint tails.
-/
public theorem later_gap
    {factor : Rational} {query : Canonical} {base : entry.NamedRayBase factor query}
    {firstRim firstRay lastRim lastRay : Nat} {firstRequest lastRequest : CertifiedProgram.Request}
    (first : entry.NamedRayPrimitiveStage base firstRim firstRay firstRequest)
    (last : entry.NamedRayPrimitiveStage base lastRim lastRay lastRequest)
    (rimOrder : firstRim ≤ lastRim) (rayOrder : firstRay ≤ lastRay) :
    let left := first.selected.cache.model
    let right := last.selected.cache.model
    let scale := retained.modelScale entry.component
    let rimError := quarterRadius entry.boundaryParameter.errorScale firstRim
    let rayError := quarterRadius base.parameter.val.errorScale firstRay
    normSq (first.increment.val - last.increment.val) ≤
      2 * (4 * (quarterRadius scale left.1 + quarterRadius scale right.1) *
        normSq (first.ray.val - first.rim.val) +
        2 * (denseLipschitzBound right.2.primitive.value (retained.seed entry.component).domain *
          (rimError + rayError))) := by
  let left := first.selected.cache.model
  let right := last.selected.cache.model
  let domain := (retained.seed entry.component).domain
  have firstRimInside : domain.Contains first.rim.val :=
    Eq.mpr (congrArg domain.Contains first.rim.property) (entry.boundaryParameter_in_model firstRim)
  have lastRimInside : domain.Contains last.rim.val :=
    Eq.mpr (congrArg domain.Contains last.rim.property) (entry.boundaryParameter_in_model lastRim)
  have firstRayInside : domain.Contains first.ray.val :=
    Eq.mpr (congrArg domain.Contains first.ray.property) (base.sample_in_model firstRay)
  have lastRayInside : domain.Contains last.ray.val :=
    Eq.mpr (congrArg domain.Contains last.ray.property) (base.sample_in_model lastRay)
  have rimGap : normSq (first.rim.val - last.rim.val) ≤ quarterRadius entry.boundaryParameter.errorScale firstRim :=
    (congrArg₂ (fun a b : Canonical => normSq (a - b)) first.rim.property last.rim.property).trans_le
      ((normSq_sub_symm _ _).trans_le (entry.boundaryParameter.later_close rimOrder))
  have rayGap : normSq (first.ray.val - last.ray.val) ≤ quarterRadius base.parameter.val.errorScale firstRay :=
    (congrArg₂ (fun a b : Canonical => normSq (a - b)) first.ray.property last.ray.property).trans_le
      ((normSq_sub_symm _ _).trans_le (base.parameter.val.later_close rayOrder))
  have original := retained.mixed_increment_gap_of_restaging retained entry.component left.1 right.1 left.2 right.2
    (origin := first.rim.val) (finish := first.ray.val)
    (rightOrigin := last.rim.val) (rightFinish := last.ray.val)
    firstRimInside firstRayInside firstRimInside firstRayInside lastRimInside lastRayInside rimGap rayGap
  exact (congrArg₂ (fun a b : Canonical => normSq (a - b))
    first.increment.property last.increment.property).trans_le original

end BoundaryGrid.ComponentPoint.NamedRayPrimitiveStage
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
