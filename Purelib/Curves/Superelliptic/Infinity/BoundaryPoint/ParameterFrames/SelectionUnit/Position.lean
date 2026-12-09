module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames.Selection
public import Purelib.Curves.Superelliptic.Infinity.Parameters.Bounds
import Purelib.RootIsolation.Power.Localization

/-!
# Native position of the selected parameter program

The original localization gives a bounded native index. The component
length and the retained degree identify that index with the actual
Inputs.get call at the same complete endpoint header.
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

/-- The selected root's original native position in a supplied retained component. -/
@[expose] public def nativePosition (selection : header.Selection program)
    (component : Fin prepared.components.components.length) :
    Fin (prepared.components.component component).2.labels.length :=
  let index := ownerIndex selection.selected
  ⟨index.val, index.isLt.trans_eq
    (selection.roots.val.degree.property.trans (prepared.components.component_length component).symm)⟩

/-- Read the selected program through the original input bank when its root branch is higher. -/
private theorem parameter_at_higher {point : Point saved payment source endpoint}
    {roots : Roots (requested := requested) point} (inputs : Inputs (point := point) roots)
    (original : payment.ParameterRoots point.val point.property.2 requested) (same : roots = PSum.inr original)
    (component : Fin prepared.components.components.length)
    (native : Fin (prepared.components.component component).2.labels.length) :
    Inputs.parameter inputs (Roots.nativeIndex roots component native) =
      original.parameter
        (Roots.nativeIndex (PSum.inr original : Roots (requested := requested) point) component native) := by
  subst roots
  rfl

/-- The actual component input at this native position is the selected retained root program. -/
public theorem nativeParameter_eq (selection : header.Selection program)
    (component : Fin prepared.components.components.length) :
    Inputs.parameter header.inputs (Roots.nativeIndex header.roots component (selection.nativePosition component)) =
      selection.roots.val.parameter (ownerIndex selection.selected) := by
  let roots : Roots (requested := requested) header.point := PSum.inr selection.roots.val
  have index : Roots.nativeIndex roots component (selection.nativePosition component) =
      ownerIndex selection.selected := Fin.ext rfl
  exact (parameter_at_higher header.inputs selection.roots.val selection.roots.property component
    (selection.nativePosition component)).trans (congrArg selection.roots.val.parameter index)

end ComponentPoint.CacheHeader.Selection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
