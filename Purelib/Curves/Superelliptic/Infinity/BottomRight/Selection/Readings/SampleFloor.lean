module

import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection.Readings.Localization
import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames.Selection
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Curves.Superelliptic.Differentials.Polynomial
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Gaussian.UnitCircle.Quarter
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Intervals

/-!
# Read the retained bottom-right sample floor

The original paid comparison bounds all samples from its retained left
index.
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

/-- Read the original selected program's paid sample floor with its retained lower bound. -/
@[expose] public def anchorSelectionFloor (payments : SourcePayments saved initial requested) (sheet : Fin sheets)
    (lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth))
    (cache : Prepared.SourceOutputs.ToEnd lower) (index : Fin curve.rootDegree.value)
    (normalization : Prepared.SourceOutputs.NormalizedToEnd lower cache index)
    (samplerStart bankStart : Nat)
    (selection : BottomRightSelection payments sheet lower cache index normalization samplerStart bankStart) :
    let target := anchorSelectionTarget payments sheet lower cache index normalization
      samplerStart bankStart selection
    let sampler := anchorSelectionSampler payments sheet lower cache index normalization
      samplerStart bankStart selection
    let witness := anchorSelectionWitness payments sheet lower cache index normalization
      samplerStart bankStart selection
    ComponentPoint.CacheHeader.Selection.PaidSampleFloor target sampler witness samplerStart bankStart :=
  selection.floor

/-- Read the exact left index of the selection's original paid sample floor. -/
@[expose] public def anchorSelectionFloorIndex (payments : SourcePayments saved initial requested) (sheet : Fin sheets)
    (lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth))
    (cache : Prepared.SourceOutputs.ToEnd lower) (index : Fin curve.rootDegree.value)
    (normalization : Prepared.SourceOutputs.NormalizedToEnd lower cache index)
    (samplerStart bankStart : Nat)
    (selection : BottomRightSelection payments sheet lower cache index normalization samplerStart bankStart) : Nat :=
  selection.floor.val.leftIndex

end SourcePayments.Radial

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
