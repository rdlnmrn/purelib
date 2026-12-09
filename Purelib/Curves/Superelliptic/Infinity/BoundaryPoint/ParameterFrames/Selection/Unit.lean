module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames.SelectionUnit.Cache
import Purelib.RootIsolation.Power.Localization

/-!
# Selected parameter unit at a signed point

The supplied signed point has the same complete selected header. Its
original Inputs.get value and native parameter are read through that
header identity.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace ComponentPoint.CacheHeader.Selection

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Localization (ownerIndex)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra} {source : Fin saved.sources.positions.length}
  {requested : Nat} {endpoint : Subdivision.Endpoint}
  {header : CacheHeader saved payment source requested endpoint} {program : GeometricApproximation}

/-- When the header is read from a signed Point, the selected unit is its exact original cache. -/
public theorem nativeUnit_of_point (selection : header.Selection program)
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
    {originalPayment : OuterRadius retained extra}
    (entry : ComponentPoint saved originalPayment source coordinates sheet requested endpoint)
    (samePayment : originalPayment = payment) (sameHeader : HEq header entry.cacheHeader)
    (component : Fin prepared.components.components.length) :
    let original := Inputs.get entry.inputs component (selection.nativePosition component)
    HEq (selection.nativeUnit component) original ∧
      (selection.nativeUnit component).value = original.value := by
  subst originalPayment
  have same : header = entry.cacheHeader := eq_of_heq sameHeader
  subst header
  exact selection.nativeUnit_original component

/-- The same signed point reads the selected whole parameter at its original native position. -/
public theorem nativeParameter_of_point (selection : header.Selection program)
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
    {originalPayment : OuterRadius retained extra}
    (entry : ComponentPoint saved originalPayment source coordinates sheet requested endpoint)
    (samePayment : originalPayment = payment) (sameHeader : HEq header entry.cacheHeader)
    (component : Fin prepared.components.components.length) :
    let native := Roots.nativeIndex entry.roots component (selection.nativePosition component)
    Inputs.parameter entry.inputs native = selection.roots.val.parameter (ownerIndex selection.selected) := by
  subst originalPayment
  have same : header = entry.cacheHeader := eq_of_heq sameHeader
  subst header
  exact selection.nativeParameter_eq component

end ComponentPoint.CacheHeader.Selection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
