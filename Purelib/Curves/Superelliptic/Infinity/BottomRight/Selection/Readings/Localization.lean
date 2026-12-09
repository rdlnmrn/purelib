module

import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames.Selection
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Curves.Superelliptic.Differentials.Polynomial
import Purelib.Geometry.Gaussian.UnitCircle.Quarter
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Intervals

/-!
# Read the retained bottom-right localization

The actual target header, sampler and localization witness come from the
same original signed selection.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

namespace SourcePayments.Radial

/-- Read the same actual sampler from its retained bottom-right localization. -/
@[expose] public def anchorSelectionSampler (payments : SourcePayments saved initial requested) (sheet : Fin sheets)
    (lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth))
    (cache : Prepared.SourceOutputs.ToEnd lower) (index : Fin curve.rootDegree.value)
    (normalization : Prepared.SourceOutputs.NormalizedToEnd lower cache index)
    (samplerStart bankStart : Nat)
    (selection : BottomRightSelection payments sheet lower cache index normalization samplerStart bankStart) :
    GeometricApproximation :=
  selection.sampler.val

/-- Read the original bottom-right target header, with its retained row identity. -/
@[expose] public def anchorSelectionTarget (payments : SourcePayments saved initial requested) (sheet : Fin sheets)
    (lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth))
    (cache : Prepared.SourceOutputs.ToEnd lower) (index : Fin curve.rootDegree.value)
    (normalization : Prepared.SourceOutputs.NormalizedToEnd lower cache index)
    (samplerStart bankStart : Nat)
    (selection : BottomRightSelection payments sheet lower cache index normalization samplerStart bankStart) :
    let width := selection.width
    let row := selection.row
    ComponentPoint.CacheHeader saved saved.payment (row.val.source width.val width.property)
      requested Subdivision.Endpoint.last :=
  selection.target.val

/-- The selected target header is the complete retained cyclic-successor bank header. -/
public theorem anchorSelectionTarget_eq (payments : SourcePayments saved initial requested) (sheet : Fin sheets)
    (lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth))
    (cache : Prepared.SourceOutputs.ToEnd lower) (index : Fin curve.rootDegree.value)
    (normalization : Prepared.SourceOutputs.NormalizedToEnd lower cache index)
    (samplerStart bankStart : Nat)
    (selection : BottomRightSelection payments sheet lower cache index normalization samplerStart bankStart) :
    let width := selection.width
    let row := selection.row
    let source := row.val.source width.val width.property
    anchorSelectionTarget payments sheet lower cache index normalization samplerStart bankStart selection =
      Fibres.ParameterBank.targetHeader curve prepared charts rows retained payments.bank source :=
  selection.target.property

/-- Read the same localization certificate retained in the selected target header. -/
@[expose] public def anchorSelectionWitness (payments : SourcePayments saved initial requested) (sheet : Fin sheets)
    (lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth))
    (cache : Prepared.SourceOutputs.ToEnd lower) (index : Fin curve.rootDegree.value)
    (normalization : Prepared.SourceOutputs.NormalizedToEnd lower cache index)
    (samplerStart bankStart : Nat)
    (selection : BottomRightSelection payments sheet lower cache index normalization samplerStart bankStart) :
    let target := anchorSelectionTarget payments sheet lower cache index normalization
      samplerStart bankStart selection
    let sampler := anchorSelectionSampler payments sheet lower cache index normalization
      samplerStart bankStart selection
    target.Selection sampler :=
  selection.selection

end SourcePayments.Radial

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
