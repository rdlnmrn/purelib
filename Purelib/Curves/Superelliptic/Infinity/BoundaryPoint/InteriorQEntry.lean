module

import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.FibreConstruction
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.FibrePair
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header
import Purelib.Curves.Superelliptic.Infinity.Boundary.Fibres
public import Purelib.Curves.Superelliptic.Infinity.Boundary.Grid
public import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
import Purelib.Curves.Superelliptic.Infinity.Parameters.Realization
import Purelib.Curves.Superelliptic.Infinity.Parameters
public import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Curves.Superelliptic.Branches.Grid
public import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Differentials.Polynomial
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Field
public import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
public import Purelib.Riemann.Branches.ClearSheetContinuation
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget

/-!
# Interior q fibres on the original signed boundary occurrence

Prepare the retained interior point and q fibre from the original paid
radius, using the unchanged occurrence, source and dyadic endpoint.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section PointContinuation

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

/-- The actual radius branch has the same numerical radius as the retained ordinary bank.

The proof uses only the original payment and radius readbacks followed
by scalar congruence. No whole prepared cache is reduced or compared.
-/
private theorem componentRadius_eq
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (radius : ParameterRadius retained movementStart) (read : saved.radius = radius) :
    saved.framed.bank.radius = radius.payment.radius.val := by
  have paymentRead := congrArg
    (fun payment : OuterRadius retained saved.radius.extraWidths => payment.radius.val) saved.payment_eq
  have branchRead := congrArg
    (fun radius : ParameterRadius retained movementStart => radius.payment.radius.val) read
  exact saved.radius_eq.trans (paymentRead.trans branchRead)

/-- Each original subdivision endpoint on the same signed source meets that actual paid radius.

Original SourceOccurrences boundary membership supplies the uniform norm
floor. The exact saved radius branch transports only its scalar radius,
so no endpoint containment or outside certificate is asked of a caller.
-/
private theorem componentPoint_outside
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (radius : ParameterRadius retained movementStart) (read : saved.radius = radius)
    (source : Fin saved.sources.positions.length) (endpoint : Subdivision.Endpoint) :
    radius.payment.radius.val ^ 2 ≤ normSq ((saved.occurrences.get source).point endpoint.parameter) :=
  Eq.mp (congrArg (fun radius : Rational => radius ^ 2 ≤
    normSq ((saved.occurrences.get source).point endpoint.parameter)) (componentRadius_eq saved radius read))
    (saved.occurrences.point_norm_lower source endpoint.inside)

section InteriorQEntryProducer

variable (curve prepared charts rows retained)

/-- Prepare one actual interior Point and its same-budget q fibre from the original paid branch.

The original point factory constructs its inputs and ordinary matching
once. Its actual branch supplies either one saved higher realization or
one linear q fibre with its original name entries. The pair constructors
retain those values under the supplied common degree and budget. The
outside bound comes from this source's original saved radius and key.
-/
public def prepareInteriorQEntry
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (radius : ParameterRadius retained movementStart) (read : saved.radius = radius)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (requested : Nat) (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree.val)
    (anchor : ComponentPoint saved radius.payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree_eq : anchor.roots.degree.val = degree.val) (endpoint : Subdivision.Endpoint) :
    ComponentPoint.QEntry (saved := saved) (payment := radius.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) degree.val budget
      (fun time => ((saved.occurrences.get source).point time)⁻¹) (fun _ => rfl) endpoint := by
  let point := (saved.occurrences.get source).point endpoint.parameter
  have outside := componentPoint_outside saved radius read source endpoint
  let actual := OuterRadius.prepareFibreAt curve prepared charts rows retained radius radius.payment rfl
    point outside requested
  rcases actual with ⟨parameters, matched⟩
  cases parameters with
  | inl reciprocal =>
    rcases reciprocal with ⟨one, inputs⟩
    exact ComponentPoint.prepareLinearQEntry curve prepared charts rows retained saved radius.payment
      source coordinates sheet requested degree budget endpoint outside one inputs matched
  | inr higherParameters =>
    rcases higherParameters with ⟨_two, roots, inputs⟩
    let realization := OuterRadius.ParameterRoots.prepareRealization roots
    exact ComponentPoint.prepareHigherQEntry curve prepared charts rows retained saved radius.payment
      source coordinates sheet requested anchor degree.val degree_eq budget
      (fun time => ((saved.occurrences.get source).point time)⁻¹) (fun _ => rfl)
      endpoint outside roots inputs matched realization

end InteriorQEntryProducer

end PointContinuation

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
