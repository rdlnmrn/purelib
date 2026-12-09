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
import Purelib.Data.Nat.Coprime.Basic
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames.Selection
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Ramification
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters.Homotopy.Circuit
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Provenance.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Data.Rat.Fraction
import Purelib.Riemann.Branches.ClearSheetContinuation

/-!
# Bottom-right selection from the retained boundary anchor

The original anchor and normalized circuit suffix provide the first and
last programs selected in the original target header. The selected
sampler retains its comparison and positive sample floor.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.Data.Nat.Coprime.Basic (CoprimeCertificate)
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

set_option genInjectivity false in
/-- Actual anchored endpoint programs and their selection in the original bottom-right parameter-root cache.

The complete first header, native width, located coarse row and complete
target header are retained with their original readbacks. Both products
use the same saved anchor and supplied suffix normalization. The final
sampler, the target's original localization selection and their paid
comparison remain values. The comparison also retains a positive tail floor;
this view makes no continuation or phase-action claim.
-/
public structure BottomRightSelection (payments : SourcePayments saved initial requested) (sheet : Fin sheets)
    (lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth))
    (cache : Prepared.SourceOutputs.ToEnd lower) (index : Fin curve.rootDegree.value)
    (normalization : Prepared.SourceOutputs.NormalizedToEnd lower cache index)
    (programStart rootStart : Nat) where
  /-- The retained source header at the first boundary occurrence. -/
  anchor : {value : ComponentPoint.CacheHeader saved saved.payment (firstSource (saved := saved)) requested
      ⟨0, by constructor <;> decide⟩ //
    value = Fibres.ParameterBank.sourceHeader curve prepared charts rows retained payments.bank firstSource}
  /-- The retained dyadic refinement width of the boundary grid. -/
  width : {value : Nat // value = 2 ^ saved.meshes.refined.depth}
  /-- The located coarse bottom-right boundary row. -/
  row : {value : saved.sources.BottomRightRow // value = saved.sources.locateBottomRight}
  /-- The retained target header at the located bottom-right source. -/
  target : {value : ComponentPoint.CacheHeader saved saved.payment
      (row.val.source width.val width.property) requested ⟨1, by constructor <;> decide⟩ //
    value = Fibres.ParameterBank.targetHeader curve prepared charts rows retained payments.bank
      (row.val.source width.val width.property)}
  /-- The product of the original anchor program with the normalized initial suffix value. -/
  first :
    let position := anchorPosition payments sheet
    let anchorIndex := ComponentPoint.Roots.nativeIndex anchor.val.roots position.1 position.2
    let anchorProgram := CoherentNamed.ofApproximation (anchor.val.parameter anchorIndex).toApproximation
    {value : CoherentNamed // value = CoherentNamed.mul anchorProgram normalization.first}
  /-- The product of the original anchor program with the normalized final suffix value. -/
  last :
    let position := anchorPosition payments sheet
    let anchorIndex := ComponentPoint.Roots.nativeIndex anchor.val.roots position.1 position.2
    let anchorProgram := CoherentNamed.ofApproximation (anchor.val.parameter anchorIndex).toApproximation
    {value : CoherentNamed // value = CoherentNamed.mul anchorProgram normalization.last}
  /-- Named equivalence identifying the initial anchored product with the original anchor program. -/
  firstRead :
    let position := anchorPosition payments sheet
    let anchorIndex := ComponentPoint.Roots.nativeIndex anchor.val.roots position.1 position.2
    let anchorProgram := CoherentNamed.ofApproximation (anchor.val.parameter anchorIndex).toApproximation
    NamedEquivalent first.val.name anchorProgram.name
  /-- The geometric approximation formed from the final anchored product name. -/
  sampler : {value : GeometricApproximation // value = GeometricApproximation.ofNamed last.val.name}
  /-- The localization selection of the final sampler in the retained target header. -/
  selection : target.val.Selection sampler.val
  /-- The paid sample floor bounding the selected sampler from below. -/
  floor : ComponentPoint.CacheHeader.Selection.PaidSampleFloor target.val sampler.val selection
    programStart rootStart

set_option cleanup.letToHave false in
/-- Multiply the same saved anchor by both normalized suffix endpoints and select the actual bottom-right endpoint.

Coprimality identifies the original parameter exponent with the original
circuit's sheet count. The source and located target headers supply the
same reciprocal corner parameters; finite product powers therefore pay
the original target localization directly. No new frame, root isolation,
anchor or suffix program is prepared. The selected root's actual comparison
pays a positive lower bound for all later samples of the same final sampler.
-/
public def selectBottomRight (payments : SourcePayments saved initial requested) (radial : Radial payments)
    (coprime : CoprimeCertificate sheets curve.polynomial.natDegree) (sheet : Fin sheets)
    (lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth))
    (cache : Prepared.SourceOutputs.ToEnd lower) (index : Fin curve.rootDegree.value)
    (normalization : Prepared.SourceOutputs.NormalizedToEnd lower cache index)
    (programStart rootStart : Nat) :
    BottomRightSelection payments sheet lower cache index normalization programStart rootStart := by
  let anchor := Fibres.ParameterBank.sourceHeader curve prepared charts rows retained payments.bank
    (firstSource (saved := saved))
  let width := 2 ^ saved.meshes.refined.depth
  let row := saved.sources.locateBottomRight
  let source := row.source width rfl
  let target := Fibres.ParameterBank.targetHeader curve prepared charts rows retained payments.bank source
  let position := anchorPosition payments sheet
  let anchorIndex := ComponentPoint.Roots.nativeIndex anchor.roots position.1 position.2
  let anchorProgram := CoherentNamed.ofApproximation (anchor.parameter anchorIndex).toApproximation
  let first := CoherentNamed.mul anchorProgram normalization.first
  have firstRead : NamedEquivalent first.name anchorProgram.name :=
    (Congruence.coherentMul_respects anchorProgram anchorProgram normalization.first
      (CoherentNamed.Coherence.exact 1) (NamedEquivalent.refl _) normalization.first_unit).trans
        (Arithmetic.Mul.coherentMul_one_right anchorProgram)
  have degreeRead : curve.infinityBasePower = curve.rootDegree.value :=
    CoprimeCurve.infinityBasePower_eq ⟨curve, coprime⟩
  have higherPower : 2 ≤ curve.infinityBasePower :=
    Eq.mpr (congrArg (fun count : Nat => 2 ≤ count) degreeRead) curve.sheetsAtLeastTwo
  have anchorDegree : anchor.degree.val.value = curve.rootDegree.value :=
    anchor.degree.property.trans degreeRead
  have anchorEquation := NamedEquivalent.transport
    (congrArg (fun count : Nat => (Name.Coherent.Power.namedPower anchorProgram count).name) anchorDegree)
    rfl (anchor.parameter_equation anchorIndex)
  let normalized : {value : CoherentNamed // value = normalization.normalizedSource lower} :=
    ⟨normalization.last, normalization.last_eq_normalizedSource⟩
  let denominatorUnit := normalization.denominator_unit
  let product := normalization.prepareNormalizedSourceProduct denominatorUnit anchorProgram anchorEquation
    lower normalized
  let last := product.1.val
  let sampler := GeometricApproximation.ofNamed last.name
  have firstSourceRead : firstSource (saved := saved) = saved.occurrences.firstSource := Fin.ext rfl
  have anchorPoint : anchor.point.val = radial.reflection.base :=
    anchor.point.property.1.trans
      ((congrArg (fun source : Fin saved.sources.positions.length => (saved.occurrences.get source).point 0)
        firstSourceRead).trans radial.reflection.base_eq.symm)
  have scalarRead : anchor.point.val⁻¹ * Quarter.unitCircuitMultiplier .fourth = target.point.val⁻¹ :=
    (congrArg (fun point : Canonical => point⁻¹ * Quarter.unitCircuitMultiplier .fourth) anchorPoint).trans
      ((radial.reflection.bottomRight_reciprocal row width rfl).trans
        (congrArg (fun point : Canonical => point⁻¹) target.point.property.1.symm))
  have productEquation : Provenance.Power.PowerIdentity last curve.rootDegree.value
      (anchor.point.val⁻¹ * Quarter.unitCircuitMultiplier .fourth) :=
    product.2
  have actualEquation := NamedEquivalent.transport
    (congrArg (fun count : Nat => (Name.Coherent.Power.namedPower last count).name) degreeRead.symm)
    (congrArg (fun point : Canonical => (CoherentNamed.Coherence.exact point).name) scalarRead) productEquation
  have sampledEquation := Provenance.Power.PowerIdentity.transport
    (second := CoherentNamed.ofApproximation sampler.toApproximation) actualEquation
    (GeometricApproximation.ofNamed_equivalent last.name)
  let selected := target.select higherPower sampler sampledEquation
  let floor := ComponentPoint.CacheHeader.Selection.prepareSampleFloor target sampler selected programStart rootStart
  exact ⟨⟨anchor, rfl⟩, ⟨width, rfl⟩, ⟨row, rfl⟩, ⟨target, rfl⟩,
    ⟨first, rfl⟩, ⟨last, product.1.property⟩, firstRead, ⟨sampler, rfl⟩, selected, floor⟩

namespace BottomRightSelection

/-- Read the original anchor program used in both saved normalized endpoint products. -/
@[expose] public def anchorProgram {payments : SourcePayments saved initial requested} {sheet : Fin sheets}
    {lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth)}
    {cache : Prepared.SourceOutputs.ToEnd lower} {index : Fin curve.rootDegree.value}
    {normalization : Prepared.SourceOutputs.NormalizedToEnd lower cache index} {programStart rootStart : Nat}
    (selection : BottomRightSelection payments sheet lower cache index normalization programStart rootStart) :
    CoherentNamed :=
  let anchor := selection.anchor.val
  let position := anchorPosition payments sheet
  let native := ComponentPoint.Roots.nativeIndex anchor.roots position.1 position.2
  CoherentNamed.ofApproximation (anchor.parameter native).toApproximation

end BottomRightSelection

end SourcePayments.Radial

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
