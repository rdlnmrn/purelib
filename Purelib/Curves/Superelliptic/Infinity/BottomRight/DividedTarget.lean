module

public import Purelib.Curves.Superelliptic.Infinity.Radial
public import Purelib.Curves.Superelliptic.Infinity.Orbit
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank.EndpointHeaders
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames.Selection.SampleFloor
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames
public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Intervals
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Geometry.Gaussian.UnitCircle.Quarter
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Ramification
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters.Homotopy.Circuit
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.Coordinates
public import Purelib.Approximation.Gaussian.Provenance.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Data.Rat.Fraction
import Purelib.Riemann.Branches.ClearSheetContinuation

import Purelib.Approximation.Gaussian.Name.Coherent.Power.Product
import Purelib.Data.Nat.Division
public import Purelib.Data.Fin.Bijection.Decomposition.Positions

/-! # The original bottom-right target at the divided infinity base power -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

namespace SourcePayments.Radial

/-- Carry a normalized circuit source through the original divisor power.

The existing full-degree quotient is used once. Its original power
equation supplies the divided exponent after composing named powers.
-/
private def dividedQuotient (quotient : CoherentNamed) (divisor exponent originalPower : Nat)
    {parameter : Canonical} (balance : divisor * exponent = originalPower)
    (equation : Provenance.Power.PowerIdentity quotient originalPower parameter) :
    (factor : {value : CoherentNamed // value = Name.Coherent.Power.namedPower quotient divisor}) ×
      Provenance.Power.PowerIdentity factor.val exponent parameter :=
  let factor := Name.Coherent.Power.namedPower quotient divisor
  ⟨⟨factor, rfl⟩,
    (Name.Coherent.Power.namedPower_compose quotient divisor exponent).trans
      (NamedEquivalent.transport
        (congrArg (fun count : Nat => (Name.Coherent.Power.namedPower quotient count).name) balance.symm)
        rfl equation)⟩

set_option genInjectivity false in
/-- The actual anchored circuit source with its power equation at the original signed target.

The original first table identifies both the infinity component and the
local parameter root. The same saved bottom-right row determines the
signed target header. The divisor power is retained separately from its
product with the original anchor program.
-/
public structure DividedBottomRightTarget (payments : SourcePayments saved initial requested) (sheet : Fin sheets)
    (lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth))
    (cache : Prepared.SourceOutputs.ToEnd lower) (index : Fin curve.rootDegree.value)
    (normalization : Prepared.SourceOutputs.NormalizedToEnd lower cache index) where
  /-- The retained source header at the first boundary occurrence. -/
  anchor : {value : ComponentPoint.CacheHeader saved saved.payment (firstSource (saved := saved)) requested
      ⟨0, by constructor <;> decide⟩ //
    value = Fibres.ParameterBank.sourceHeader curve prepared charts rows retained payments.bank firstSource}
  /-- The retained component-decomposition position of the anchor sheet. -/
  position : {value : Position prepared.components.decomposition // value = anchorPosition payments sheet}
  /-- The retained dyadic refinement width of the boundary grid. -/
  width : {value : Nat // value = 2 ^ saved.meshes.refined.depth}
  /-- The located coarse bottom-right boundary row. -/
  row : {value : saved.sources.BottomRightRow // value = saved.sources.locateBottomRight}
  /-- The retained target header at the located bottom-right source. -/
  target : {value : ComponentPoint.CacheHeader saved saved.payment
      (row.val.source width.val width.property) requested ⟨1, by constructor <;> decide⟩ //
    value = Fibres.ParameterBank.targetHeader curve prepared charts rows retained payments.bank
      (row.val.source width.val width.property)}
  /-- The ramification-divisor power of the normalized suffix endpoint. -/
  factor : {value : CoherentNamed // value =
    Name.Coherent.Power.namedPower normalization.last curve.ramificationDivisor}
  /-- The product of the original anchor program with the divisor-power factor. -/
  product :
    let anchorIndex := ComponentPoint.Roots.nativeIndex anchor.val.roots position.val.1 position.val.2
    let anchorProgram := CoherentNamed.ofApproximation (anchor.val.parameter anchorIndex).toApproximation
    {value : CoherentNamed // value = CoherentNamed.mul anchorProgram factor.val}
  /-- The divided-base power equation at the retained target reciprocal point. -/
  equation : Provenance.Power.PowerIdentity product.val curve.infinityBasePower target.val.point.val⁻¹

set_option cleanup.letToHave false in
/-- Read the actual original component anchor and target and pay their divided-power product.

The original normalized circuit source has the full sheet exponent.
Its divisor power has the original divided base exponent. The reflected
corner equation then pays that product at the exact signed endpoint.
-/
public def prepareDividedBottomRightTarget (payments : SourcePayments saved initial requested)
    (radial : Radial payments) (sheet : Fin sheets)
    (lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth))
    (cache : Prepared.SourceOutputs.ToEnd lower) (index : Fin curve.rootDegree.value)
    (normalization : Prepared.SourceOutputs.NormalizedToEnd lower cache index) :
    DividedBottomRightTarget payments sheet lower cache index normalization := by
  let anchor := Fibres.ParameterBank.sourceHeader curve prepared charts rows retained payments.bank firstSource
  let position := anchorPosition payments sheet
  let width := 2 ^ saved.meshes.refined.depth
  let row := saved.sources.locateBottomRight
  let source := row.source width rfl
  let target := Fibres.ParameterBank.targetHeader curve prepared charts rows retained payments.bank source
  let anchorIndex := ComponentPoint.Roots.nativeIndex anchor.roots position.1 position.2
  let anchorProgram := CoherentNamed.ofApproximation (anchor.parameter anchorIndex).toApproximation
  have anchorEquation : Provenance.Power.PowerIdentity anchorProgram curve.infinityBasePower anchor.point.val⁻¹ :=
    NamedEquivalent.transport
      (congrArg (fun count : Nat => (Name.Coherent.Power.namedPower anchorProgram count).name)
        anchor.degree.property) rfl (anchor.parameter_equation anchorIndex)
  have balance : curve.ramificationDivisor * curve.infinityBasePower = curve.rootDegree.value :=
    (Nat.mul_comm curve.ramificationDivisor curve.infinityBasePower).trans
      (Purelib.Data.Nat.Division.div_mul_cancel curve.ramificationDivisor_dvd_sheets)
  let factor := dividedQuotient normalization.last curve.ramificationDivisor curve.infinityBasePower
    curve.rootDegree.value balance normalization.last_equation
  let product := CoherentNamed.mul anchorProgram factor.1.val
  have productEquation := Provenance.Power.PowerIdentity.mul_of_value
    (⟨product, rfl⟩ : {value : CoherentNamed // value = CoherentNamed.mul anchorProgram factor.1.val})
    anchorEquation factor.2
  have firstSourceRead : firstSource (saved := saved) = saved.occurrences.firstSource := Fin.ext rfl
  have anchorPoint : anchor.point.val = radial.reflection.base :=
    anchor.point.property.1.trans
      ((congrArg (fun source : Fin saved.sources.positions.length => (saved.occurrences.get source).point 0)
        firstSourceRead).trans radial.reflection.base_eq.symm)
  have targetPoint : anchor.point.val⁻¹ * Quarter.unitCircuitMultiplier .fourth = target.point.val⁻¹ :=
    (congrArg (fun point : Canonical => point⁻¹ * Quarter.unitCircuitMultiplier .fourth) anchorPoint).trans
      ((radial.reflection.bottomRight_reciprocal row width rfl).trans
        (congrArg (fun point : Canonical => point⁻¹) target.point.property.1.symm))
  have equation : Provenance.Power.PowerIdentity product curve.infinityBasePower target.point.val⁻¹ :=
    NamedEquivalent.transport rfl
      (congrArg (fun point : Canonical => (CoherentNamed.Coherence.exact point).name) targetPoint) productEquation
  exact ⟨⟨anchor, rfl⟩, ⟨position, rfl⟩, ⟨width, rfl⟩, ⟨row, rfl⟩, ⟨target, rfl⟩,
    factor.1, ⟨product, rfl⟩, equation⟩

end SourcePayments.Radial
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
