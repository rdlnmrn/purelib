module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.CornerClocks
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames.Selection
public import Purelib.Approximation.Gaussian.Geometric.PositivePowerRoot
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Realization
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Composition
import Purelib.Approximation.Gaussian.Provenance.Power
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Riemann.RootContinuation.RootOwnerFrames
import Purelib.RootIsolation.Power.Localization
import Purelib.Tactic.Ring

/-!
# Positive corner-ray localization in the original signed lift

An exact ordinary-base hit gives the positive scalar radicand of the
primitive corner ray. Its real root samples retain a positive floor.
Multiplying by the original corner gives a name at the same reciprocal
base point. The supplied signed endpoint's saved roots classify that
name in the same original bank and distinguish its signed parameter.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Geometry.Rational
open Affine.Segment
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Approximation.Gaussian
open Geometric (GeometricApproximation PositivePowerRoot)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.RootIsolation.Power.Localization (ownerIndex)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric (exact_equivalent)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length} {corner : Fin 4} {clock : Rational}
  {hit : Ray.Hit (saved.occurrences.get source).key.1 (saved.occurrences.get source).key.2
    (cornerBaseDirection curve corner) clock}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat}

local notation "clockEndpoint" => cornerClockEndpoint saved source corner hit

/-- Multiplying by an embedded real reading scales both exact Gaussian coordinates. -/
private theorem realPoint_mul_eq_scale (scalar : Rational) (point : Canonical) :
    realPoint scalar * point = scale scalar point := by
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.RationalEmbedding.realPoint_re, Gaussian.RationalEmbedding.realPoint_im,
      Gaussian.Scale.scale_re, Gaussian.Scale.scale_im] <;>
    ring1

/-- The supplied signed endpoint's actual parameter root bank contains a localized positive corner-ray name.

The exact positive real-root program, its actual geometric corner product
and the localization at the same reciprocal point remain stored. The
original physical signed endpoint is a value argument and indexes the
complete original cache used by the selection.
-/
@[expose] def CornerLift
    (entry : ComponentPoint saved payment source coordinates sheet requested clockEndpoint) : Type _ :=
  let scalar := Ray.factor (cornerBaseDirection curve corner) ((saved.occurrences.get source).point clock)
  let vertex := Box.Square.corner 1 corner
  (root : PositivePowerRoot scalar⁻¹ entry.roots.degree.val) ×
    (ray : {value : GeometricApproximation // value = root.geometric.mul (.exact vertex)}) ×
      entry.cacheHeader.Selection ray.val

/-- Build a positive corner-ray name and localize it using the original signed endpoint's saved higher-root bank.

The exact scalar clock supplies the same reciprocal root equation.
The real-root and corner-product samples are computed once, and the
selection consumes the original endpoint's existing complete isolation.
-/
def prepareCornerLift
    (entry : ComponentPoint saved payment source coordinates sheet requested clockEndpoint)
    (higherPower : 2 ≤ curve.infinityBasePower) : CornerLift (hit := hit) entry := by
  let point := (saved.occurrences.get source).point clock
  let scalar := Ray.factor (cornerBaseDirection curve corner) point
  let vertex := Box.Square.corner 1 corner
  let degree := entry.roots.degree.val
  have degreeRead : degree.value = curve.infinityBasePower := entry.roots.degree.property
  have candidate := cornerClock_point_and_reciprocal_eq saved source corner hit
  have scalarPositive : 0 < scalar := candidate.1
  have positive := Purelib.Data.Rat.Fraction.Order.Field.inv_pos_direct scalarPositive
  let root := PositivePowerRoot.prepare scalar⁻¹ positive degree
  let exactVertex := GeometricApproximation.exact vertex
  let ray := root.geometric.mul exactVertex
  let rootName := CoherentNamed.ofApproximation root.geometric.toApproximation
  let vertexName := CoherentNamed.ofApproximation exactVertex.toApproximation
  let rayName := CoherentNamed.ofApproximation ray.toApproximation
  have cornerEquation : Provenance.Power.PowerIdentity vertexName degree.value (vertex ^ degree.value) :=
    Provenance.Power.PowerIdentity.transport (Name.Coherent.Power.namedPower_exact vertex degree.value)
      (exact_equivalent vertex).symm
  let product := CoherentNamed.mul rootName vertexName
  have productEquation : Provenance.Power.PowerIdentity product degree.value
      (realPoint scalar⁻¹ * vertex ^ degree.value) :=
    Provenance.Power.PowerIdentity.mul root.equation cornerEquation
  have sampleComparison : NamedEquivalent product.name rayName.name :=
    Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
      root.geometric.toApproximation exactVertex.toApproximation ray.toApproximation
      (GeometricApproximation.mul_sample root.geometric exactVertex)
  have rayEquation := productEquation.transport sampleComparison.symm
  have pointRead : entry.point.val = point :=
    entry.point.property.1.trans
      (congrArg (saved.occurrences.get source).point (cornerClockEndpoint_parameter saved source corner hit))
  have baseRead : realPoint scalar⁻¹ * vertex ^ degree.value = entry.point.val⁻¹ :=
    (realPoint_mul_eq_scale scalar⁻¹ (vertex ^ degree.value)).trans
      ((congrArg (fun count : Nat => scale scalar⁻¹ (vertex ^ count)) degreeRead).trans
        (candidate.2.2.symm.trans (congrArg (fun value : Canonical => value⁻¹) pointRead).symm))
  have equation : Provenance.Power.PowerIdentity rayName curve.infinityBasePower entry.point.val⁻¹ :=
    NamedEquivalent.transport
      (congrArg (fun count : Nat => (Name.Coherent.Power.namedPower rayName count).name) degreeRead)
      (congrArg (fun value : Canonical => (Coherence.exact value).name) baseRead) rayEquation
  exact ⟨root, ⟨ray, rfl⟩, entry.cacheHeader.select higherPower ray equation⟩

namespace CornerLift

local notation "cornerLiftAt" => @CornerLift sheets curve prepared charts coefficients rows start retained neighborhoods
  higher movementStart saved extra payment source corner clock hit coordinates sheet requested

/-- A supplied geometric corner product retains the positive samples of its original real root. -/
private theorem geometric_sample_on_ray {radicand : Rational} {degree : Nat.Positive.RootDegree}
    (root : PositivePowerRoot radicand degree) (vertex : Canonical)
    (ray : GeometricApproximation) (same : ray = root.geometric.mul (.exact vertex)) (stage : Nat) :
    let scalar := (root.geometric.sample stage).re
    0 < scalar ∧ ray.sample stage = scale scalar vertex := by
  let original := root.geometric.sample stage
  have real : original = realPoint original.re :=
    Gaussian.Basic.ext (Gaussian.RationalEmbedding.realPoint_re _).symm
      ((root.sample_real stage).trans (Gaussian.RationalEmbedding.realPoint_im _).symm)
  have sample := congrArg (fun value : GeometricApproximation => value.sample stage) same
  refine ⟨root.lower_pos.trans_le (root.sample_lower stage), ?_⟩
  exact sample.trans ((GeometricApproximation.mul_sample root.geometric (.exact vertex) stage).trans
    ((congrArg₂ (· * ·) real (GeometricApproximation.exact_sample vertex stage)).trans
      (realPoint_mul_eq_scale _ _)))

/-- Every original corner-root sample is an exact positive multiple of the same unit square corner. -/
theorem sample_on_ray
    {entry : ComponentPoint saved payment source coordinates sheet requested clockEndpoint}
    (lift : cornerLiftAt entry) (stage : Nat) :
    let scalar : Rational := (lift.1.geometric.sample stage).re
    0 < scalar ∧ lift.2.1.val.sample stage = scale scalar (Box.Square.corner 1 corner) :=
  geometric_sample_on_ray lift.1 (Box.Square.corner 1 corner) lift.2.1.val lift.2.1.property stage

/-- Retag the selected higher-root index by its original header branch equality. -/
private def selectionIndex {endpoint : Subdivision.Endpoint}
    (header : ComponentPoint.CacheHeader saved payment source requested endpoint)
    (ray : GeometricApproximation) (selected : header.Selection ray) : Fin header.roots.degree.val.value :=
  let same := congrArg
    (fun roots : ComponentPoint.Roots (requested := requested) header.point => roots.degree.val.value)
    selected.roots.property
  Fin.cast same.symm (ownerIndex selected.selected)

/-- Read the selected corner-ray owner in the same native index type as the supplied signed endpoint. -/
def index
    {entry : ComponentPoint saved payment source coordinates sheet requested clockEndpoint}
    (lift : cornerLiftAt entry) : Fin entry.roots.degree.val.value :=
  selectionIndex entry.cacheHeader lift.2.1.val lift.2.2

/-- The retained parameter input reads the localized higher-root stream at exactly its original index. -/
private theorem parameter_read {endpoint : Subdivision.Endpoint}
    {point : ComponentPoint.Point saved payment source endpoint}
    (roots : ComponentPoint.Roots (requested := requested) point)
    (inputs : ComponentPoint.Inputs roots)
    (original : payment.ParameterRoots point.val point.property.2 requested)
    (same : roots = PSum.inr original) (position : Fin original.degree.val.value) :
    let degreeRead := congrArg
      (fun roots : ComponentPoint.Roots (requested := requested) point => roots.degree.val.value) same
    ComponentPoint.Inputs.parameter inputs (Fin.cast degreeRead.symm position) = original.parameter position := by
  cases same
  rfl

/-- Read the original localized comparison at its native index using the same supplied cache header. -/
private def selectionEquivalent {endpoint : Subdivision.Endpoint}
    (header : ComponentPoint.CacheHeader saved payment source requested endpoint)
    (ray : GeometricApproximation) (selected : header.Selection ray) :
    let index := selectionIndex header ray selected
    let parameter := ComponentPoint.Inputs.parameter header.inputs index
    NamedEquivalent ray.toApproximation.toNamed (CoherentNamed.ofApproximation parameter.toApproximation).name :=
  let read := parameter_read header.roots header.inputs selected.roots.val selected.roots.property
    (ownerIndex selected.selected)
  selected.equivalent.transport rfl (congrArg (fun value : GeometricApproximation =>
    (CoherentNamed.ofApproximation value.toApproximation).name) read.symm)

/-- Compare the actual ray name with the original parameter program at its selected native owner. -/
def equivalent_at
    {entry : ComponentPoint saved payment source coordinates sheet requested clockEndpoint}
    (lift : cornerLiftAt entry) :
    let chosen := @index sheets curve prepared charts coefficients rows start retained neighborhoods
      higher movementStart saved extra payment source corner clock hit coordinates sheet requested entry lift
    let parameter := ComponentPoint.Inputs.parameter entry.inputs chosen
    NamedEquivalent lift.2.1.val.toApproximation.toNamed
      (CoherentNamed.ofApproximation parameter.toApproximation).name :=
  selectionEquivalent entry.cacheHeader lift.2.1.val lift.2.2

/-- The original root occurrence names distinguish a selected parameter from the other retained indices. -/
private def compareAt {endpoint : Subdivision.Endpoint}
    {point : ComponentPoint.Point saved payment source endpoint}
    {roots : ComponentPoint.Roots (requested := requested) point} {inputs : ComponentPoint.Inputs roots}
    (realized : ComponentPoint.Realization roots inputs) (ray : Name.Basic.Named)
    (selected native : Fin roots.degree.val.value)
    (comparison : NamedEquivalent ray
      (CoherentNamed.ofApproximation (ComponentPoint.Inputs.parameter inputs selected).toApproximation).name) :
    let name := (CoherentNamed.ofApproximation (ComponentPoint.Inputs.parameter inputs native).toApproximation).name
    PSum (NamedEquivalent ray name) (NamedEquivalent ray name → False) := by
  let names := fun index : Fin roots.degree.val.value =>
    (CoherentNamed.ofApproximation (ComponentPoint.Inputs.parameter inputs index).toApproximation).name
  by_cases same : selected = native
  · exact .inl (comparison.transport rfl (congrArg names same))
  · refine .inr (fun candidate => same ?_)
    let firstRead := ComponentPoint.Realization.original_equivalent realized selected
    let lastRead := ComponentPoint.Realization.original_equivalent realized native
    exact (ComponentPoint.Realization.actual realized).2.val.distinguish selected native
      (firstRead.symm.trans (comparison.symm.trans (candidate.trans lastRead)))

/-- Reject or certify the corner ray by comparing its owner to the original signed endpoint's native lift. -/
def compareSigned
    {entry : ComponentPoint saved payment source coordinates sheet requested clockEndpoint}
    (lift : cornerLiftAt entry) :
    let native := entry.nativeIndex entry.roots.degree.val rfl
    let original := ComponentPoint.Inputs.parameter entry.inputs native
    let name := (CoherentNamed.ofApproximation original.toApproximation).name
    PSum (NamedEquivalent lift.2.1.val.toApproximation.toNamed name)
      (NamedEquivalent lift.2.1.val.toApproximation.toNamed name → False) :=
  let chosen := @index sheets curve prepared charts coefficients rows start retained neighborhoods
    higher movementStart saved extra payment source corner clock hit coordinates sheet requested entry lift
  let read := @equivalent_at sheets curve prepared charts coefficients rows start retained neighborhoods
    higher movementStart saved extra payment source corner clock hit coordinates sheet requested entry lift
  compareAt entry.realization lift.2.1.val.toApproximation.toNamed chosen
    (entry.nativeIndex entry.roots.degree.val rfl) read

end CornerLift

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
