module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeLabels
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header

/-! # The original selected parameter name in its retained prepared native fibre -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.RootIsolation.Power (Frame)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Data.Gaussian.Norm.Basic (normSq)

namespace ComponentPoint

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {requested : Nat}
  {endpoint : Subdivision.Endpoint}

/-- The saved selected q parameter agrees with its original prepared fibre root at the exact native index.

The frame identity comes from the original trace or endpoint fibre pair.
The retained root comparison uses the selected Point's own source name
and the cached prepared root at its actual native label.
-/
public def preparedParameter_equivalent
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (degree : Nat.Positive.RootDegree) (same : entry.roots.degree.val = degree)
    (parameter : Canonical)
    (parameter_eq : parameter = ((saved.occurrences.get source).point endpoint.parameter)⁻¹)
    {lower upper : Rational} {budget : ParameterBudget lower upper degree} {paid : lower ≤ normSq parameter}
    (fibre : ParameterBudget.FibreAt budget parameter paid)
    (original : fibre.original = entry.frameAt degree same parameter parameter_eq) :
    NamedEquivalent ((fibre.frame.owners (entry.nativeIndex degree same)).value fibre.original.1).name
      entry.boundaryParameter.toApproximation.toNamed := by
  let position := entry.position.val
  let label := entry.roots.nativeIndex position.1 position.2
  let index := entry.nativeIndex degree same
  have originalName := entry.original_name degree same parameter parameter_eq fibre.original original label index rfl
  let preparedName := fibre.original_equivalent index
  let raw := entry.realization.original_equivalent label
  have boundaryRead : entry.boundaryParameter = Inputs.parameter entry.inputs label :=
    congrArg (fun chosen : Position prepared.components.decomposition =>
      Inputs.parameter entry.inputs (entry.roots.nativeIndex chosen.1 chosen.2)) entry.selected_position
  exact (preparedName.symm.transport rfl originalName).trans
    (raw.symm.transport rfl (congrArg (fun value : GeometricApproximation => value.toApproximation.toNamed)
      boundaryRead.symm))

end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
