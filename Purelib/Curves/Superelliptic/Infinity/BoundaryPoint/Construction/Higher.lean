module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.RootIsolation.Power.Frame
import Purelib.Data.Nat.Positive
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.Observations
import Purelib.Curves.Superelliptic.Infinity.Parameters.Realization

/-!
# Higher-power boundary point construction

The supplied matching, signed samples and realization determine the original
point. Its parameter, frame and cache header readbacks retain those owners.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open OuterRadius.ReciprocalInputs
open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power (Frame)

section PointSetup

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

section ComponentPointProducer

variable (curve prepared charts rows retained)

/-- Add one signed point comparison and its normalization to supplied original higher fibre values.

The actual source inverse, mesh, root family, inputs and ordinary matching
are passed as values. One original Samples producer and one signed
comparison run, then one observation is retained before edge requests.
-/
def prepareComponentPoint
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {extra : Option (List Rational)} (payment : OuterRadius retained extra)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (requested : Nat) (endpoint : Subdivision.Endpoint) (point : Canonical)
    (outside : payment.radius.val ^ 2 ≤ normSq point)
    (point_eq : point = (saved.occurrences.get source).point endpoint.parameter)
    (roots : payment.ParameterRoots point outside requested) (inputs : roots.Inputs)
    (matched : ParameterRoots.FibreMatchingAt roots inputs)
    (realization : OuterRadius.ParameterRoots.Realization roots) :
    ComponentPoint saved payment source coordinates sheet requested endpoint := by
  let occurrence := saved.occurrences.get source
  let readings := Occurrence.samples saved.meshes.cells saved.meshes.refined occurrence coordinates
    sheet endpoint.parameter endpoint.inside
  let compared := ParameterRoots.FibreMatchingAt.compareSignedSamples matched readings point_eq
  let observation := prepareComponentObservation curve prepared charts roots inputs matched readings compared
  exact ComponentPoint.mk ⟨point, point_eq, outside⟩ (PSum.inr roots) inputs matched readings compared
    observation realization

end ComponentPointProducer

section ComponentPointHeaderReadbacks

variable (curve prepared charts rows retained)

/-- The higher constructor retains its exact supplied parameter and realization header.

The signed Samples, comparison and observation occupy the other original
fields. Their construction cannot change the supplied Point, root family,
input bank, matching or actual saved realization read by this projection.
-/
theorem prepareComponentPoint_cacheHeader
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {extra : Option (List Rational)} (payment : OuterRadius retained extra)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (requested : Nat) (endpoint : Subdivision.Endpoint) (point : Canonical)
    (outside : payment.radius.val ^ 2 ≤ normSq point)
    (point_eq : point = (saved.occurrences.get source).point endpoint.parameter)
    (roots : payment.ParameterRoots point outside requested) (inputs : roots.Inputs)
    (matched : ParameterRoots.FibreMatchingAt roots inputs)
    (realization : OuterRadius.ParameterRoots.Realization roots) :
    ComponentPoint.cacheHeader
      (prepareComponentPoint curve prepared charts rows retained saved payment source coordinates sheet
        requested endpoint point outside point_eq roots inputs matched realization) =
      ⟨⟨point, point_eq, outside⟩, PSum.inr roots, inputs, matched, realization⟩ := by
  rfl

end ComponentPointHeaderReadbacks

end PointSetup

section PointConstructorReadbacks

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

variable (curve prepared charts rows retained)

/-- The original higher Point constructor retains its supplied parameter-root degree.

The roots and their original realization are supplied values. This scalar
projection does not depend on constructing or reducing the separate
signed observation or its normalization.
-/
theorem prepareComponentPoint_degree
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {extra : Option (List Rational)} (payment : OuterRadius retained extra)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (requested : Nat) (endpoint : Subdivision.Endpoint) (point : Canonical)
    (outside : payment.radius.val ^ 2 ≤ normSq point)
    (point_eq : point = (saved.occurrences.get source).point endpoint.parameter)
    (roots : payment.ParameterRoots point outside requested) (inputs : roots.Inputs)
    (matched : ParameterRoots.FibreMatchingAt roots inputs)
    (realization : OuterRadius.ParameterRoots.Realization roots) :
    (prepareComponentPoint curve prepared charts rows retained saved payment source coordinates sheet
      requested endpoint point outside point_eq roots inputs matched realization).roots.degree.val =
        roots.degree.val := by
  rfl

/-- The higher constructor's displayed frame is its same supplied realization under scalar transport.

The original roots determine the source degree. The supplied same-degree
proof and original point equation retag only those scalar indices; the
complete realization, owner order and root programs remain unchanged.
-/
theorem prepareComponentPoint_frameAt
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {extra : Option (List Rational)} (payment : OuterRadius retained extra)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (requested : Nat) (endpoint : Subdivision.Endpoint) (point : Canonical)
    (outside : payment.radius.val ^ 2 ≤ normSq point)
    (point_eq : point = (saved.occurrences.get source).point endpoint.parameter)
    (roots : payment.ParameterRoots point outside requested) (inputs : roots.Inputs)
    (matched : ParameterRoots.FibreMatchingAt roots inputs)
    (realization : OuterRadius.ParameterRoots.Realization roots)
    (degree : Nat.Positive.RootDegree) (same : roots.degree.val = degree) :
    (prepareComponentPoint curve prepared charts rows retained saved payment source coordinates sheet
      requested endpoint point outside point_eq roots inputs matched realization).frameAt degree
        ((prepareComponentPoint_degree curve prepared charts rows retained saved payment source coordinates sheet
          requested endpoint point outside point_eq roots inputs matched realization).trans same)
        (((saved.occurrences.get source).point endpoint.parameter)⁻¹) rfl =
      Eq.mp (congrArg (fun parameter : Canonical => Frame.Realization parameter degree)
        (congrArg (fun point : Canonical => point⁻¹) point_eq))
          (Eq.mp (congrArg (fun value : Nat.Positive.RootDegree => Frame.Realization point⁻¹ value) same)
            realization.actual) := by
  rfl

end PointConstructorReadbacks

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
