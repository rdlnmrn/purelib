module

public import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal
import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStartColumn.Terminal
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStartParameter.Suffix
public import Purelib.RootIsolation.Progressive.Power.LiftEdges
public import Purelib.Approximation.Gaussian.Provenance.Power
public import Purelib.Data.Nat.Coprime.Basic
public import Purelib.RootIsolation.Progressive.Power.Traversal.SourceProducts
import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection

/-! # The carried original source product at a reverse suffix chord's terminal point -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Power (PowerIdentity)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Coprime.Basic (CoprimeCertificate)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain (EdgeEntries)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open SourceOccurrences (ReciprocalReflection)
open BoundaryGrid.SourcePayments.Radial (bottomRightIndex lowerSuffixEdges)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
  {payments : SourcePayments saved initial requested} {sheet : Fin sheets} {index : Fin curve.rootDegree.value}
  {samplerStart bankStart comparisonStart : Nat}

/-- The original signed anchor program has the required full-degree equation at its saved inverse. -/
public def anchorPower
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart)
    (reference : clocked.radial.HeldSuffixReference clocked.lower clocked.cache)
    (coprime : CoprimeCertificate sheets curve.polynomial.natDegree) :
    PowerIdentity clocked.selection.anchorProgram curve.rootDegree.value reference.inverse.val := by
  let selection := clocked.selection
  let header := selection.1.val
  let position := anchorPosition payments sheet
  let label := ComponentPoint.Roots.nativeIndex header.roots position.1 position.2
  let anchor := selection.anchorProgram
  have degreeRead : header.degree.val.value = curve.rootDegree.value :=
    header.degree.property.trans (CoprimeCurve.infinityBasePower_eq ⟨curve, coprime⟩)
  have sourceRead : firstSource (saved := saved) = saved.occurrences.firstSource := Fin.ext rfl
  have anchorPoint : header.point.val = clocked.radial.reflection.base :=
    header.point.property.1.trans
      ((congrArg (fun source => (saved.occurrences.get source).point 0)
        sourceRead).trans clocked.radial.reflection.base_eq.symm)
  have inverseRead : header.point.val⁻¹ = reference.inverse.val :=
    (congrArg (fun point : Canonical => point⁻¹) anchorPoint).trans reference.inverse.property.symm
  exact NamedEquivalent.transport
    (congrArg (fun count : Nat => (Name.Coherent.Power.namedPower anchor count).name) degreeRead)
    (congrArg (fun point : Canonical => (CoherentNamed.Coherence.exact point).name) inverseRead)
    (header.parameter_equation label)

/-- The retained original product at the end of a reversed chord satisfies the canonical terminal equation.

The selected lifted slot belongs to the chord phase. Its source ordinal
selects the actual carried traversal root along the same retained suffix
and signed anchor. The terminal value uses the same native chart parameter
and original degree as the eventual canonical root fibre.
-/
public def chordEndProduct
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart)
    (reference : clocked.radial.HeldSuffixReference clocked.lower clocked.cache)
    (coprime : CoprimeCertificate sheets curve.polynomial.natDegree)
    (ordinal : Fin (lowerSuffixEdges clocked.lower clocked.cache).length)
    (chord : (clocked.cache.chain.liftParameterEdgePhase ordinal.rev).2 = (0 : Fin 3))
    (requests : EdgeEntries.PointRequests clocked.cache.chain)
    (traversal : clocked.lower.ToEndPointTraversal clocked.cache index clocked.normalization
      clocked.selection.anchorProgram requests) :
    let row := clocked.selection.row.val
    (product : CoherentNamed) × PowerIdentity product payments.bank.degree.val.value
      (reference.suffixParameterAt row ordinal Subdivision.Endpoint.last Subdivision.Endpoint.last) := by
  let lower := clocked.lower
  let cache := clocked.cache
  let normalization := clocked.normalization
  let selection := clocked.selection
  let row := selection.row.val
  let phase := cache.chain.liftParameterEdgePhase ordinal.rev
  let sourceIndex := Fin.cast cache.chain.originalParameterEdges_length phase.1
  let base := reference.inverse.val
  let vertex := (cache.chain.sourceVertices.get sourceIndex).value
  let product := EdgeEntries.PointTraversal.initialProductAt cache.chain cache.sources cache.target cache.saved.edges
    cache.roots traversal.1 (lower.label index) normalization.denominator.1 normalization.denominator.2
    selection.anchorProgram requests traversal.2 sourceIndex base normalization.denominator_unit
    (anchorPower clocked reference coprime)
  have vertexRead : ((lowerSuffixEdges lower cache).get ordinal.rev).1 = vertex :=
    cache.chain.liftParameterEdgePhase_source ordinal.rev chord
  have parameterRead : reference.suffixParameterAt row ordinal Subdivision.Endpoint.last Subdivision.Endpoint.last =
      base * vertex :=
    (reference.suffixParameter_reference_end row ordinal).trans
      ((congrArg (fun point : Canonical => point * base) vertexRead).trans (Gaussian.Basic.mul_comm vertex base))
  have degreeRead : payments.bank.degree.val.value = curve.rootDegree.value :=
    payments.bank.degree.property.trans (CoprimeCurve.infinityBasePower_eq ⟨curve, coprime⟩)
  have equation : PowerIdentity product.1 payments.bank.degree.val.value
      (reference.suffixParameterAt row ordinal Subdivision.Endpoint.last Subdivision.Endpoint.last) :=
    NamedEquivalent.transport
      (congrArg (fun count : Nat => (Name.Coherent.Power.namedPower product.1 count).name) degreeRead.symm)
      (congrArg (fun point : Canonical => (CoherentNamed.Coherence.exact point).name) parameterRead.symm) product.2
  exact ⟨product.1, equation⟩

/-- The carried product of `chordEndProduct` is directly `PointTraversal.initialProductAt` at the chord's ordinal. -/
public theorem chordEndProduct_fst_eq
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart)
    (reference : clocked.radial.HeldSuffixReference clocked.lower clocked.cache)
    (coprime : CoprimeCertificate sheets curve.polynomial.natDegree)
    (ordinal : Fin (lowerSuffixEdges clocked.lower clocked.cache).length)
    (chord : (clocked.cache.chain.liftParameterEdgePhase ordinal.rev).2 = (0 : Fin 3))
    (requests : EdgeEntries.PointRequests clocked.cache.chain)
    (traversal : clocked.lower.ToEndPointTraversal clocked.cache index clocked.normalization
      clocked.selection.anchorProgram requests) :
    let lower := clocked.lower
    let cache := clocked.cache
    let normalization := clocked.normalization
    let selection := clocked.selection
    let phase := cache.chain.liftParameterEdgePhase ordinal.rev
    let sourceIndex := Fin.cast cache.chain.originalParameterEdges_length phase.1
    (clocked.chordEndProduct reference coprime ordinal chord requests traversal).1 =
      (EdgeEntries.PointTraversal.initialProductAt cache.chain cache.sources cache.target cache.saved.edges
        cache.roots traversal.1 (lower.label index) normalization.denominator.1 normalization.denominator.2
        selection.anchorProgram requests traversal.2 sourceIndex reference.inverse.val
        normalization.denominator_unit (anchorPower clocked reference coprime)).1 := by
  rfl

end SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
