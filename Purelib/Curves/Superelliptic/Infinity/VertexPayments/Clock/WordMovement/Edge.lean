module

public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.Word.Primitive
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeSteps.Chords.Movement
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.NativeCuts.Movement
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Refinement
import Purelib.Tactic.Ring

/-! # The paid native q movement of one retained scheduled child edge -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourceVertexPayments

open SourceComponentSampling (BranchPayments)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat} {branch : BranchPayments retained saved.radius}
  {bank : Fibres.ParameterBank saved requested}

open Purelib.Data.List (DependentProduct)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction.Order
open ComponentSampling.PaidVertices (depth targets refinedTraceParent prepareSubspanMovement)
open ComponentPoint.NativeSteps.Chords (movementRate)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision
  (Endpoint EndpointWord ParameterEdge dyadicEdges parameterEdgesFrom)

namespace ClockWord

variable (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)
  (intervals : List ParameterEdge) {spatialDepth : Nat}
  (intervalsRead : intervals = dyadicEdges spatialDepth .first .last)
  (host : Fin intervals.length) {additional : Nat}
  (endpoints : EndpointWord additional (intervals.get host).left (intervals.get host).right)
  (word : ClockWord payments endpoints.val)
  (entries : DependentProduct endpoints.val (QEntryAt payments word))

/-- The paid floor and exact original signed q bound for one scheduled child. -/
@[expose] public def ChildMovement
    (child : Fin (dyadicEdges additional (intervals.get host).left (intervals.get host).right).length)
    (error : Rational) : Type :=
    let edge := (dyadicEdges additional (intervals.get host).left (intervals.get host).right).get child
    {floor : Nat // ∀ stage, floor ≤ stage →
      normSq (reciprocalAt payments word stage (endpoints.leftIndex child) -
        reciprocalAt payments word stage (endpoints.rightIndex child)) ≤
        (8 * (movementRate saved source) ^ 2) * (edge.right.parameter - edge.left.parameter) ^ 2 + 8 * error ^ 2}

include intervalsRead entries in
set_option cleanup.letToHave false in
/-- Pay the original adjacent q samples on one child of the held host word.

The aligned child chooses its original paid native trace edge by
ordinal. Its two cached q fibres keep the same bounded clock entries
and Point frames. The native comparison pays the requested reading
error at one stage for those original observations.
-/
public def prepareChildMovement
    (traceFits : depth saved.radius branch payments.values ≤ spatialDepth + additional)
    (child : Fin (dyadicEdges additional (intervals.get host).left (intervals.get host).right).length)
    (error : Rational) (positive : 0 < error) :
    ChildMovement payments intervals host endpoints word child error := by
  unfold ChildMovement
  intro edge
  let vertices := payments.values
  let trace := parameterEdgesFrom .first (targets saved.radius branch vertices)
  let parent := refinedTraceParent saved.radius branch vertices intervals intervalsRead additional host child traceFits
  let parentEdge := trace.get parent.val
  have parentMember : parentEdge ∈ trace := List.get_mem trace parent.val
  let firstIndex := endpoints.leftIndex child
  let lastIndex := endpoints.rightIndex child
  let firstClock := endpoints.val.get firstIndex
  let lastClock := endpoints.val.get lastIndex
  let firstStored := DependentProduct.get endpoints.val entries firstIndex
  let lastStored := DependentProduct.get endpoints.val entries lastIndex
  let first := firstStored.val
  let last := lastStored.val
  have firstRead : firstClock.parameter = edge.left.parameter :=
    congrArg Endpoint.parameter (endpoints.get_leftIndex child)
  have lastRead : lastClock.parameter = edge.right.parameter :=
    congrArg Endpoint.parameter (endpoints.get_rightIndex child)
  have before := parent.property.1.trans_eq firstRead.symm
  have after := lastRead.trans_le parent.property.2.2
  have ordered := firstRead.trans_le (parent.property.2.1.trans_eq lastRead.symm)
  let paid := prepareSubspanMovement saved.radius branch vertices parentEdge parentMember
    first last before ordered after error positive
  refine ⟨paid.val, fun stage later => ?_⟩
  have firstValue : first.1.boundaryParameter.sample stage = reciprocalAt payments word stage firstIndex :=
    congrArg (fun entry => entry.boundaryParameter.sample stage) firstStored.property
  have lastValue : last.1.boundaryParameter.sample stage = reciprocalAt payments word stage lastIndex :=
    congrArg (fun entry => entry.boundaryParameter.sample stage) lastStored.property
  have values := congrArg₂ (fun first last : Canonical => normSq (first - last)) firstValue lastValue
  have width : (firstClock.parameter - lastClock.parameter) ^ 2 =
      (edge.right.parameter - edge.left.parameter) ^ 2 := by
    rewrite [firstRead, lastRead]
    ring1
  have scale := congrArg (fun value => (8 * (movementRate saved source) ^ 2) * value + 8 * error ^ 2) width
  exact values.symm.trans_le ((paid.property stage later).trans_eq scale)

end ClockWord
end BoundaryGrid.SourceVertexPayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
