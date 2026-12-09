module

public import Purelib.Curves.Superelliptic.Infinity.BottomRight.Column
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames.Selection.BoxComparison
public import Purelib.Approximation.Gaussian.Geometric.Tail
import Purelib.Curves.Superelliptic.Infinity.BottomRight
import Purelib.Curves.Superelliptic.Infinity.Radial.Preparation
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames.Selection
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Ramification
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.Nat.Coprime.Basic
import Purelib.Geometry.Gaussian.UnitCircle.Quarter
import Purelib.Geometry.Rational.Box.Interior
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Intervals
import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Preparation

/-!
# First clocked selection and paid tail of an orbit frame

The original source payments determine the normalized suffix, selected
sampler and first bottom-right column. A subsequent box payment keeps
the same selected sampler's tail from the paid comparison's left index.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Data.Nat.Coprime.Basic (CoprimeCertificate)
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

namespace SourcePayments.Radial

set_option genInjectivity false in
/-- The original radial bank, normalized suffix, paid selection and clocked column.

The requested clocks and the original source payments determine the same
two retained selections and source-circuit caches.
-/
public structure OrbitFrameAnchor.ClockedSelection (payments : SourcePayments saved initial requested)
    (sheet : Fin sheets) (index : Fin curve.rootDegree.value) (samplerStart bankStart comparisonStart : Nat) where
  /-- The prepared radial reflection and perimeter bank on the retained source payments. -/
  radial : Radial payments
  /-- The fourth-quarter circuit source outputs retained from the component loop. -/
  lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth)
  /-- The suffix cache extending the fourth-quarter source outputs to the end. -/
  cache : Prepared.SourceOutputs.ToEnd lower
  /-- The normalized suffix values at the selected root-degree index. -/
  normalization : Prepared.SourceOutputs.NormalizedToEnd lower cache index
  /-- The bottom-right target selection paid at the requested sampler and bank starts. -/
  selection : BottomRightSelection payments sheet lower cache index normalization samplerStart bankStart
  /-- The first clocked comparison column prepared at the selected bottom-right source. -/
  firstColumn : BottomRightFirstClockedColumn payments radial sheet lower cache index normalization
    samplerStart bankStart comparisonStart selection

set_option cleanup.letToHave false in
/-- Prepare the actual radial bank and selection before binding the same first clocked column.

The original retained payments supply all radial inputs. The circuit
suffix is normalized once and its selection is passed to the same column.
-/
public def prepareOrbitFrameClockedSelection (payments : SourcePayments saved initial requested)
    (coprime : CoprimeCertificate sheets curve.polynomial.natDegree) (sheet : Fin sheets)
    (index : Fin curve.rootDegree.value) (samplerStart bankStart comparisonStart : Nat) :
    OrbitFrameAnchor.ClockedSelection payments sheet index samplerStart bankStart comparisonStart := by
  let radial := SourcePayments.prepareRadial payments
  let actual := prepared.components.loop
  let quarter := actual.frames.prepareQuarter .fourth
  let lower := actual.prepareSourceOutputs quarter
  let cache := Prepared.SourceOutputs.prepareToEnd actual lower
  let normalization := Prepared.SourceOutputs.prepareNormalizedToEnd actual lower cache index
  let selection := selectBottomRight payments radial coprime sheet lower cache index normalization
    samplerStart bankStart
  let firstColumn := prepareBottomRightFirstClockedColumn payments radial sheet lower cache index normalization
    samplerStart bankStart comparisonStart selection
  exact ⟨radial, lower, cache, normalization, selection, firstColumn⟩

/-- The original clocked selection retains the suffix prepared from its own saved lower source. -/
public theorem prepareOrbitFrameClockedSelection_cache
    (payments : SourcePayments saved initial requested)
    (coprime : CoprimeCertificate sheets curve.polynomial.natDegree) (sheet : Fin sheets)
    (index : Fin curve.rootDegree.value) (samplerStart bankStart comparisonStart : Nat) :
    let clocked := prepareOrbitFrameClockedSelection payments coprime sheet index samplerStart bankStart comparisonStart
    clocked.cache = Prepared.SourceOutputs.prepareToEnd prepared.components.loop clocked.lower := (rfl)

universe u

/-- Retain one paid comparison with the sampler tail beginning at its original left index. -/
@[expose] public def OrbitFrameAnchor.BoxTail (BoxPayment : Type u) (leftIndex : BoxPayment → Nat)
    (sampler : GeometricApproximation) : Type u :=
  (paid : BoxPayment) × {value : GeometricApproximation // value = sampler.tail (leftIndex paid)}

/-- Keep the original paid comparison and the sampler tail using exactly its left index. -/
@[expose] public def OrbitFrameAnchor.SelectedBoxTail {source : Fin saved.sources.positions.length}
    (target : ComponentPoint.CacheHeader saved saved.payment source requested Subdivision.Endpoint.last)
    (sampler : GeometricApproximation) (selected : target.Selection sampler) (middle : Box)
    (floorIndex bankStart : Nat) : Type _ :=
  let comparison := ComponentPoint.CacheHeader.Selection.BoxComparison target sampler selected
    middle floorIndex bankStart
  OrbitFrameAnchor.BoxTail comparison (fun paid => paid.val.leftIndex) sampler

set_option cleanup.letToHave false in
/-- Run the original box payment once and keep the tail of the same sampled program. -/
public def prepareOrbitFrameBoxTail {source : Fin saved.sources.positions.length}
    (target : ComponentPoint.CacheHeader saved saved.payment source requested Subdivision.Endpoint.last)
    (sampler : GeometricApproximation) (selected : target.Selection sampler) (middle : Box)
    (firstStrict : saved.payment.box.StrictInterior middle) (floorIndex bankStart : Nat) :
    OrbitFrameAnchor.SelectedBoxTail target sampler selected middle floorIndex bankStart := by
  let paid := ComponentPoint.CacheHeader.Selection.prepareBoxComparison target sampler selected
    middle firstStrict floorIndex bankStart
  exact ⟨paid, ⟨sampler.tail paid.val.leftIndex, rfl⟩⟩

end SourcePayments.Radial

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
