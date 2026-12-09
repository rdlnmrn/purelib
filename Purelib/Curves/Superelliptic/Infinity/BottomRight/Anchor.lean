module

public import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection
import Purelib.Curves.Superelliptic.Infinity.Radial.SeedFrames
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.QMatching.IndexSpine
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank.EndpointHeaders
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.RowFrames.Originals
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves.Trace
import Purelib.Geometry.Gaussian.UnitCircle.Quarter
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation
import Purelib.RootIsolation.Power.Track.Value
import Purelib.Data.Nat.Positive

/-! # The original signed anchor inside the reflected first radial fibre -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open SourceOccurrences (ReciprocalReflection)
open SourceOccurrences.ReciprocalChordSampling (HomotopyPayment)

/-- A whole original frame identity preserves its selected root at the same ordinal. -/
private theorem originalRoot_eq {sourcePoint targetPoint : Canonical} {sourceDegree targetDegree : RootDegree}
    (source : Frame.Realization sourcePoint sourceDegree) (target : Frame.Realization targetPoint targetDegree)
    (pointRead : sourcePoint = targetPoint) (degreeRead : sourceDegree = targetDegree)
    (frameRead : HEq source target) (sourceIndex : Fin sourceDegree.value) (targetIndex : Fin targetDegree.value)
    (indexRead : sourceIndex.val = targetIndex.val) :
    ((source.2.val.owners sourceIndex).value source.1) = ((target.2.val.owners targetIndex).value target.1) := by
  cases pointRead
  cases degreeRead
  exact congrArg₂ (fun original index => (original.2.val.owners index).value original.1)
    (eq_of_heq frameRead) (Fin.ext indexRead)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

/-- Equality of complete saved headers preserves their original frames at their original scalar indices. -/
private theorem original_heq {source : Fin saved.sources.positions.length}
    {endpoint : Subdivision.Endpoint}
    {first last : ComponentPoint.CacheHeader saved saved.payment source requested endpoint}
    (same : first = last) : HEq first.original last.original := by
  cases same
  exact HEq.rfl

/-- Read the prepared name of an original root in the first radial fibre. -/
@[expose] public def firstPreparedName {payments : SourcePayments saved initial requested}
    (radial : Radial payments) (index : Fin payments.bank.degree.val.value) : Named :=
  let zero : Fin saved.sources.keys.length := ⟨0, saved.sources.keys_positive⟩
  let seed := radial.first.get zero
  (seed.fibre.preparedCache index).approximation.val.toNamed

namespace BottomRightSelection

/-- Compare the retained original root value to its own prepared cache name. -/
private def comparePreparedName {floor ceiling : Rational} {degree : RootDegree}
    {budget : ParameterBudget floor ceiling degree} {point : Canonical} {lower : floor ≤ normSq point}
    (fibre : ParameterBudget.FibreAt budget point lower) (index : Fin degree.value)
    (retainedRoot : CoherentNamed)
    (rootRead : retainedRoot = (fibre.original.2.val.owners index).value fibre.original.1) :
    NamedEquivalent retainedRoot.name (fibre.preparedCache index).approximation.val.toNamed := by
  let owner := fibre.original.2.val.owners index
  let originalCache := fibre.originalCache index
  let rawName := CoherentNamed.ofApproximation originalCache.tail.val
  let rawComparison := Track.root_equivalent_named_of_values fibre.original.1 owner.2
    ⟨originalCache.approximation.val, originalCache.approximation_eq⟩ originalCache.baseIndex
    originalCache.tail.val originalCache.tail.property rawName rfl retainedRoot rootRead
  exact rawComparison.trans (fibre.rawComparison index)

/-- The actual first header and first radial seed retain the same original q frame. -/
private theorem firstOriginal_heq {payments : SourcePayments saved initial requested}
    (radial : Radial payments)
    (header : ComponentPoint.CacheHeader saved saved.payment (firstSource (saved := saved)) requested
      Subdivision.Endpoint.first)
    (headerSame : header = Fibres.ParameterBank.sourceHeader curve prepared charts rows retained
      payments.bank firstSource) :
    let zero : Fin saved.sources.keys.length := ⟨0, saved.sources.keys_positive⟩
    HEq header.original (radial.first.get zero).fibre.original := by
  let signed := firstSource (saved := saved)
  let zero := Fin.cast saved.sources.positions_length signed
  let seed := radial.first.get zero
  let actualRow := payments.bank.get zero
  let raw := payments.bank.original.get zero
  let lower := Fibres.parameter_lower payments.bank.original zero
  have sourceRead : ReciprocalReflection.sourceAt zero = signed := Fin.ext rfl
  have rawSigned : raw.1.val = (saved.occurrences.get signed).point 0 :=
    Fibres.ParameterBank.source_point_eq curve prepared charts rows retained payments.bank signed
  let pointAt (source : Fin saved.sources.positions.length) := ((saved.occurrences.get source).point 0)⁻¹
  have seedPoint : pointAt signed = seed.point :=
    (congrArg pointAt sourceRead).symm.trans seed.point_eq.symm
  have rawRead : raw.1.val⁻¹ = seed.point :=
    (congrArg (fun point : Canonical => point⁻¹) rawSigned).trans seedPoint
  have headerRead : HEq header.original actualRow.1.original :=
    (original_heq headerSame).trans
      (Fibres.headerOfRow_original_heq zero raw payments.bank.degree payments.bank.budget lower
        actualRow signed Subdivision.Endpoint.first rawSigned)
  let bankPaid := lower.trans_eq (congrArg normSq rawRead)
  let bankAt := ParameterBudget.FibreAt.atValue actualRow.1 seed.point rawRead bankPaid
  have seedAtRead := HomotopyPayment.PointFibre.atValue_original seed seed.point rfl seed.lower_bound
  have seedRead : seed.fibre.original = bankAt.original :=
    seedAtRead.symm.trans (radial.seed_original zero seed.point rawRead rfl seed.lower_bound)
  have bankRead : HEq bankAt.original actualRow.1.original :=
    (heq_of_eq (ParameterBudget.FibreAt.atValue_original actualRow.1 seed.point rawRead bankPaid)).trans
      (cast_heq _ actualRow.1.original)
  exact headerRead.trans (bankRead.symm.trans (heq_of_eq seedRead.symm))

/-- Compare the actual first header's selected input to the prepared name at its original radial ordinal. -/
private def firstHeader_equivalent {payments : SourcePayments saved initial requested}
    (radial : Radial payments) (sheet : Fin sheets)
    (header : ComponentPoint.CacheHeader saved saved.payment (firstSource (saved := saved)) requested
      Subdivision.Endpoint.first)
    (headerSame : header = Fibres.ParameterBank.sourceHeader curve prepared charts rows retained
      payments.bank firstSource) :
    let position := anchorPosition payments sheet
    let native := ComponentPoint.Roots.nativeIndex header.roots position.1 position.2
    NamedEquivalent (CoherentNamed.ofApproximation (header.parameter native).toApproximation).name
      (firstPreparedName radial (anchorIndex payments sheet)) := by
  let zero : Fin saved.sources.keys.length := ⟨0, saved.sources.keys_positive⟩
  let seed := radial.first.get zero
  let position := anchorPosition payments sheet
  let headerIndex := ComponentPoint.Roots.nativeIndex header.roots position.1 position.2
  let seedIndex := anchorIndex payments sheet
  have sourceRead : ReciprocalReflection.sourceAt zero = firstSource (saved := saved) := Fin.ext rfl
  let pointAt (source : Fin saved.sources.positions.length) := ((saved.occurrences.get source).point 0)⁻¹
  have pointRead : header.point.val⁻¹ = seed.point :=
    (congrArg (fun point : Canonical => point⁻¹) header.point.property.1).trans
      ((congrArg pointAt sourceRead).symm.trans seed.point_eq.symm)
  have originalRead : HEq header.original seed.fibre.original := firstOriginal_heq radial header headerSame
  have degreeRead : header.degree.val = payments.bank.degree.val :=
    (RootDegree.mk.injEq header.degree.val.value header.degree.val.positive payments.bank.degree.val.value
      payments.bank.degree.val.positive).mpr (header.degree.property.trans payments.bank.degree.property.symm)
  have indexRead : headerIndex.val = seedIndex.val := (anchorIndex_val payments sheet).symm
  let realization := header.realization
  let retainedRoot := ComponentPoint.Realization.value realization headerIndex
  have rootRead : retainedRoot = (seed.fibre.original.2.val.owners seedIndex).value seed.fibre.original.1 :=
    (ComponentPoint.Realization.value_eq realization headerIndex).trans
      (originalRoot_eq header.original seed.fibre.original pointRead degreeRead originalRead
        headerIndex seedIndex indexRead)
  let named := CoherentNamed.ofApproximation (header.parameter headerIndex).toApproximation
  let anchorRead : NamedEquivalent named.name retainedRoot.name := header.parameter_equivalent_retained headerIndex
  let preparedRead : NamedEquivalent retainedRoot.name (firstPreparedName radial seedIndex) :=
    comparePreparedName seed.fibre seedIndex retainedRoot rootRead
  exact anchorRead.trans preparedRead

/-- Compare the actual signed anchor to the corresponding prepared root of the original first radial fibre.

The complete first header and radial seed retain the same original row
frame. Their signed native positions have the same finite ordinal. The
comparison uses that row's retained root, raw and prepared caches.
-/
public def anchor_equivalent_radial_first {payments : SourcePayments saved initial requested} {sheet : Fin sheets}
    (radial : Radial payments)
    {lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth)}
    {cache : Prepared.SourceOutputs.ToEnd lower} {index : Fin curve.rootDegree.value}
    {normalization : Prepared.SourceOutputs.NormalizedToEnd lower cache index} {samplerStart bankStart : Nat}
    (selection : BottomRightSelection payments sheet lower cache index normalization samplerStart bankStart) :
    NamedEquivalent selection.anchorProgram.name (firstPreparedName radial (anchorIndex payments sheet)) :=
  firstHeader_equivalent radial sheet selection.anchor.val selection.anchor.property

end BottomRightSelection
end SourcePayments.Radial
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
