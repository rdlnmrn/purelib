module

import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames.Selection.Unit
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames.SelectionUnit.Cache
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Localization

/-!
# Parameter and unit of a retained signed target

The selected local position belongs to the signed target read from the
retained incoming table. Its original header identifies the parameter
and entire inverse cache.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial.BottomRightSelection

open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.RootIsolation.Power.Localization (ownerIndex)
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
  {extra : Option (List Rational)} {payment originalPayment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {actualSheet : Fin sheets}
  {endpoint : Subdivision.Endpoint}
  {header : ComponentPoint.CacheHeader saved payment source requested endpoint} {program : GeometricApproximation}

/-- At its original native position, a retained signed entry reads the selected root parameter. -/
public theorem targetParameterAtEntry
    (witness : header.Selection program)
    (entry : ComponentPoint saved originalPayment source coordinates actualSheet requested endpoint)
    (samePayment : originalPayment = payment) (sameHeader : HEq header entry.cacheHeader)
    (component : Fin prepared.components.components.length)
    (samePosition : entry.position.val = ⟨component, witness.nativePosition component⟩) :
    let found := entry.position.val
    let native := ComponentPoint.Roots.nativeIndex entry.roots found.1 found.2
    ComponentPoint.Inputs.parameter entry.inputs native =
      witness.roots.val.parameter (ownerIndex witness.selected) := by
  let parameterAt (found : Position prepared.components.decomposition) : GeometricApproximation :=
    ComponentPoint.Inputs.parameter entry.inputs (ComponentPoint.Roots.nativeIndex entry.roots found.1 found.2)
  exact (congrArg parameterAt samePosition).trans
    (witness.nativeParameter_of_point entry samePayment sameHeader component)

/-- At its original native position, a retained signed entry has the selected inverse cache. -/
public theorem targetUnitAtEntry
    (witness : header.Selection program)
    (entry : ComponentPoint saved originalPayment source coordinates actualSheet requested endpoint)
    (samePayment : originalPayment = payment) (sameHeader : HEq header entry.cacheHeader)
    (component : Fin prepared.components.components.length)
    (samePosition : entry.position.val = ⟨component, witness.nativePosition component⟩) :
    let actual := ComponentPoint.Inputs.get entry.inputs entry.position.val.1 entry.position.val.2
    HEq (witness.nativeUnit component) actual ∧ (witness.nativeUnit component).value = actual.value := by
  let native := witness.nativePosition component
  let position : Position prepared.components.decomposition := ⟨component, native⟩
  have original := witness.nativeUnit_of_point entry samePayment sameHeader component
  have read (found : Position prepared.components.decomposition) (same : found = position) :
      let chosen := ComponentPoint.Inputs.get entry.inputs component native
      let actual := ComponentPoint.Inputs.get entry.inputs found.1 found.2
      HEq chosen actual ∧ chosen.value = actual.value := by
    subst found
    exact ⟨HEq.rfl, rfl⟩
  have aligned := read entry.position.val samePosition
  exact ⟨original.1.trans aligned.1, original.2.trans aligned.2⟩

end SourcePayments.Radial.BottomRightSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
