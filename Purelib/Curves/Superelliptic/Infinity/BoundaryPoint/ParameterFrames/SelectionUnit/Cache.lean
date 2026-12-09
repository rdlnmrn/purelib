module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames.SelectionUnit.Position
import Purelib.RootIsolation.Power.Localization

/-!
# Reading the selected parameter's actual component inverse cache

The original component index determines one Inputs.get lookup. Its
retained root-program equality changes only the cache index and keeps
the complete selected unit and its value.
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

/-- Change only the parameter index of the original component inverse cache. -/
private def castUnit (component : Fin prepared.components.components.length)
    {first second : GeometricApproximation} (same : first = second)
    {firstInside : ∀ stage, (charts.coordinates component).box.Contains (first.sample stage)}
    {secondInside : ∀ stage, (charts.coordinates component).box.Contains (second.sample stage)}
    (unit : (charts.coordinates component).Progressive first firstInside) :
    (charts.coordinates component).Progressive second secondInside := by
  subst second
  exact unit

/-- Changing just that input index retains the complete original component inverse cache. -/
private theorem castUnit_original (component : Fin prepared.components.components.length)
    {first second : GeometricApproximation} (same : first = second)
    {firstInside : ∀ stage, (charts.coordinates component).box.Contains (first.sample stage)}
    {secondInside : ∀ stage, (charts.coordinates component).box.Contains (second.sample stage)}
    (unit : (charts.coordinates component).Progressive first firstInside) :
    let transported := castUnit component same (secondInside := secondInside) unit
    HEq transported unit ∧ transported.value = unit.value := by
  subst second
  exact ⟨HEq.rfl, rfl⟩

/-- Read this selection's actual component unit cache at its original paid root program. -/
public def nativeUnit (selection : header.Selection program)
    (component : Fin prepared.components.components.length) :
    let index := ownerIndex selection.selected
    (charts.coordinates component).Progressive (selection.roots.val.parameter index)
      (selection.roots.val.input_inside index component) :=
  castUnit component (selection.nativeParameter_eq component)
    (Inputs.get header.inputs component (selection.nativePosition component))

/-- The selected cache is the original Inputs.get value from the same complete header. -/
public theorem nativeUnit_original (selection : header.Selection program)
    (component : Fin prepared.components.components.length) :
    let original := Inputs.get header.inputs component (selection.nativePosition component)
    HEq (selection.nativeUnit component) original ∧
      (selection.nativeUnit component).value = original.value :=
  castUnit_original component (selection.nativeParameter_eq component)
    (Inputs.get header.inputs component (selection.nativePosition component))

end ComponentPoint.CacheHeader.Selection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
