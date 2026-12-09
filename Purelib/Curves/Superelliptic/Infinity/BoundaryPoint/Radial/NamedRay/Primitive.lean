module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Named.Ray
public import Purelib.Curves.Superelliptic.Infinity.Reciprocal.Primitive
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Named.Domain
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Tactic.Ring

/-! # Centered primitive stages on a retained signed infinity ray -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors
  (Occurrence)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {widths : Option (List Rational)} {payment : OuterRadius retained widths}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

set_option genInjectivity false in
/-- The signed inward increment of the original centered primitive at a named exterior-ray reading.

Both sampling stages belong to the same signed rim Point and its actual
positive radial parameter. The request selects one existing centered
Program stage. Its center and signed rim readings belong to the same
Model and pay the inward increment without rebuilding the ray value.
-/
public structure NamedRayPrimitiveStage
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    {factor : Rational} {query : Canonical} (base : entry.NamedRayBase factor query)
    (rimStage rayStage : Nat) (request : CertifiedProgram.Request) where
  /-- The sampled signed boundary rim parameter at the requested rim stage. -/
  rim : {value : Canonical // value = entry.boundaryParameter.sample rimStage}
  /-- The sampled named radial parameter at the requested ray stage. -/
  ray : {value : Canonical // value = base.parameter.val.sample rayStage}
  /-- The centered primitive program view built at the sampled ray point. -/
  view : retained.PrimitiveProgram entry.component charts.site.val.center ray.val
    (8 * retained.modelScale entry.component * normSq (ray.val - charts.site.val.center))
  /-- The prepared certified program stage for the requested tolerance. -/
  selected : CertifiedProgram.Program.Prepared view.program request
  /-- The primitive polynomial value at the chart site center. -/
  center : {value : Canonical //
    value = selected.cache.model.2.primitive.value.eval charts.site.val.center}
  /-- The centered primitive value at the sampled rim point. -/
  rimCentered : {value : Canonical //
    value = selected.cache.model.2.primitive.value.eval rim.val - center.val}
  /-- The directed inward primitive increment from the rim point to the ray point. -/
  increment : {value : Canonical // value = selected.cache.model.2.primitive.value.eval ray.val -
    selected.cache.model.2.primitive.value.eval rim.val}

/-- Read and pay the same original centered primitive at the supplied named radial parameter stage.

The selected request keeps the original Model index and sample. Its
centered ray reading is reused for the signed traversal from the rim.
Neither the chart, ambient signed point nor radial parameter is prepared again.
-/
public def prepareNamedRayPrimitiveStage
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    {factor : Rational} {query : Canonical} (base : entry.NamedRayBase factor query)
    (rimStage rayStage : Nat) (request : CertifiedProgram.Request) :
    entry.NamedRayPrimitiveStage base rimStage rayStage request := by
  let rim := entry.boundaryParameter.sample rimStage
  let ray := base.parameter.val.sample rayStage
  have rayInside : (retained.seed entry.component).domain.Contains ray := base.sample_in_model rayStage
  let view := preparePrimitiveProgram charts retained entry.component ray rayInside
  let selected := view.program.prepare request
  let original := selected.cache.model.2.primitive.value
  let center := original.eval charts.site.val.center
  let rimCentered := original.eval rim - center
  let increment := selected.cache.sample - rimCentered
  have centered : selected.cache.sample = original.eval ray - center := selected.cache.sample_eq
  have directed : increment = original.eval ray - original.eval rim :=
    (congrArg (· - rimCentered) centered).trans (by dsimp only [rimCentered]; ring1)
  exact ⟨⟨rim, rfl⟩, ⟨ray, rfl⟩, view, selected, ⟨center, rfl⟩, ⟨rimCentered, rfl⟩, ⟨increment, directed⟩⟩

/-- The actual signed coarse source and its inward ray increment in the same selected primitive Model.

The primitive stage belongs to the original prepared radial point. The
source observation is at the saved left end of that same signed coarse
occurrence. Its component and domain are those of the actual ray chart.
-/
@[expose] public def NamedRayPrimitivePath
    (sourcePoint : ComponentPoint saved payment source coordinates sheet requested .first)
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    {factor : Rational} {query : Canonical} (base : entry.NamedRayBase factor query)
    {rimStage rayStage : Nat} {request : CertifiedProgram.Request}
    (radial : entry.NamedRayPrimitiveStage base rimStage rayStage request) (sourceStage : Nat) : Type _ :=
  (origin : {value : Canonical // value = sourcePoint.boundaryParameter.sample sourceStage ∧
    (retained.seed entry.component).domain.Contains value}) ×
  let model := radial.selected.cache.model.2.primitive.value
  {signed : Canonical //
    signed = model.eval radial.rim.val - model.eval origin.val ∧
    signed + radial.increment.val = model.eval radial.ray.val - model.eval origin.val}

end BoundaryGrid.ComponentPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
