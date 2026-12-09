module

import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Named.Domain
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # Chart-domain readings of an original signed rim parameter -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors
  (Occurrence)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {widths : Option (List Rational)} {payment : OuterRadius retained widths}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

/-- An original parameter program whose every native stage lies in one specified chart’s primitive Model domain. -/
@[expose] public def ChartParameter (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) : Type :=
  {value : GeometricApproximation // ∀ stage, (retained.seed component).domain.Contains (value.sample stage)}

namespace ChartParameter

/-- Read the requested stage and its domain certificate from the one retained program. -/
@[expose] public def read {component : Fin prepared.components.components.length}
    (parameter : ChartParameter retained component) (stage : Nat) :
    {sample : Canonical // (retained.seed component).domain.Contains sample} :=
  ⟨parameter.val.sample stage, parameter.property stage⟩

/-- The stage reader uses the retained program's original sample. -/
public theorem read_eq {component : Fin prepared.components.components.length}
    (parameter : ChartParameter retained component) (stage : Nat) :
    (parameter.read stage).val = parameter.val.sample stage := rfl

end ChartParameter

/-- The boundary program of the selected signed Point in its original chart.

The supplied component equality transports only the saved Model domain witness.
The retained program uses the original matching index and inverse input.
-/
public def boundaryParameterIn
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    {component : Fin prepared.components.components.length} (same : entry.component = component) :
    {parameter : ChartParameter retained component // parameter.val = entry.boundaryParameter} :=
  ⟨⟨entry.boundaryParameter, fun stage => Eq.mp (congrArg (fun index =>
    (retained.seed index).domain.Contains (entry.boundaryParameter.sample stage)) same)
    (entry.boundaryParameter_in_model stage)⟩, rfl⟩

end BoundaryGrid.ComponentPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
