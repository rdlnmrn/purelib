module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.NamedRay.Primitive
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Named.Domain
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Tactic.Ring

/-! # Primitive increments from a signed source through its named exterior rim -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors
  (Occurrence)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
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

/-- The same original centering cancels from a difference. -/
private theorem subtract_center (rim origin center : Canonical) :
    (rim - center) - (origin - center) = rim - origin := by ring1

/-- Two directed increments through the same rim join by cancelling that rim value. -/
private theorem join_increments (origin rim finish : Canonical) :
    (rim - origin) + (finish - rim) = finish - origin := by ring1

set_option cleanup.letToHave false in
/-- Attach the native signed source increment to the already paid radial primitive stage.

The same selected primitive stage pays both increments. The source
and rim are their original parameter samples. The executable boundary
increment reuses the retained center and rim values rather than asking
the primitive Model or radial path to prepare another reading there.
-/
public def extendNamedRayPrimitivePath
    (sourcePoint : ComponentPoint saved payment source coordinates sheet requested .first)
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    {factor : Rational} {query : Canonical} (base : entry.NamedRayBase factor query)
    (sameComponent : entry.component = sourcePoint.component)
    {rimStage rayStage : Nat} {request : CertifiedProgram.Request}
    (radial : entry.NamedRayPrimitiveStage base rimStage rayStage request) (sourceStage : Nat) :
    NamedRayPrimitivePath (saved := saved) (payment := payment) (source := source) (coordinates := coordinates)
      (sheet := sheet) (requested := requested) sourcePoint entry base radial sourceStage := by
  let origin := sourcePoint.boundaryParameter.sample sourceStage
  let model := radial.selected.cache.model.2.primitive.value
  let center := radial.center.val
  let rimCentered := radial.rimCentered.val
  let signed := rimCentered - (model.eval origin - center)
  have inside : (retained.seed entry.component).domain.Contains origin :=
    Eq.mpr (congrArg (fun component => (retained.seed component).domain.Contains origin)
      sameComponent) (sourcePoint.boundaryParameter_in_model sourceStage)
  have boundaryRead : signed = model.eval radial.rim.val - model.eval origin :=
    (congrArg (· - (model.eval origin - center)) radial.rimCentered.property).trans (subtract_center _ _ _)
  have total : signed + radial.increment.val = model.eval radial.ray.val - model.eval origin :=
    (congrArg₂ (· + ·) boundaryRead radial.increment.property).trans (join_increments _ _ _)
  exact ⟨⟨origin, rfl, inside⟩, ⟨signed, boundaryRead, total⟩⟩

end BoundaryGrid.ComponentPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
