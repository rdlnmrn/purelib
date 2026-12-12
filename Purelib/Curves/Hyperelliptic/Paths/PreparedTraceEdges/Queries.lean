module

public import Purelib.Roots.Continuation.PreparedTraceEdges.Within
public import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels.Query
public import Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests.Query
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Roots.OwnerTracePath.Reverse
import Purelib.Roots.OwnerTraceReadings
import Purelib.Roots.SquareRoot.Owner.Transport
import Purelib.Polynomial.ClearSheetContinuation
import Purelib.Roots.PreparedSheetContinuationCore

open Purelib.Polynomial

/-! # Query-endpoint links inside one retained accepted moving trace edge

The same original request-fit bounds pay every ordered subinterval. Both
supplied query Owners refine its original cached prepared-source box. New
residual tails and one variation polynomial certify a link between those
exact Owners; no prepared query, step, path or continuation is replayed.
-/

public section

namespace Purelib.Roots.Continuation.PreparedTraceEdges.PreparedTraceBudget

open Purelib
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Roots.PreparedSheetContinuation (Endpoint parameterAt)
open Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels (PreparedEdge)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot (ContinuedNeighborhood)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (LocalRequest)
open Purelib.Curves.Hyperelliptic.Paths (PreparedTraceBudget)
open Purelib.Roots.OwnerTraceReadings (ownerName)
open Purelib.Roots.OwnerTracePath (OwnerLink OwnerPath)
open Purelib.Roots.SquareRoot.Owner.Transport (castOwnerParameter_heq)

/-- Ordered fractions stay ordered under the original accepted request's parameter map. -/
private theorem queryParameters_ordered {genus : Nat} {curve : HyperellipticCurve genus}
    {differential : Differential genus} (parent : PreparedEdge curve differential)
    {lower upper : Fraction.Rational} (ordered : lower ≤ upper) :
    parameterAt parent.left parent.request lower ≤ parameterAt parent.left parent.request upper := by
  rewrite [PreparedSheetContinuation.parameterAt_eq_affine, PreparedSheetContinuation.parameterAt_eq_affine]
  exact Fraction.Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl parent.left.parameter)
    (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct ordered
      (Fraction.Order.Arithmetic.sub_nonneg_direct parent.ordered))

/-- The two actual retained queries determine an oriented crop path inside their SAME original accepted parent.

The original budget pays the whole parent interval, so the derived scalar
subinterval incidence suffices. Nominal physical-point transports retain
both complete supplied query Owners; no query or parent is reconstructed.
-/
def queryPath {genus : Nat} {curve : HyperellipticCurve genus} {differential : Differential genus}
    (parent : PreparedEdge curve differential) {first last : Endpoint}
    (budget : PreparedTraceBudget parent.segment first last)
    (diameter : parent.request.rootDiameter ≤ budget.rootDiameter)
    (movement : ClearSheetContinuation.variationBound parent.segment parent.left.parameter
      parent.request.endpoint.parameter ≤ budget.movementBudget)
    (lower upper : Fraction.Rational) (lowerInside : 0 ≤ lower ∧ lower ≤ 1)
    (upperInside : 0 ≤ upper ∧ upper ≤ 1) (ordered : lower ≤ upper)
    (source : PreparedEdge.Query parent lower lowerInside) (target : PreparedEdge.Query parent upper upperInside) :
    OwnerPath curve.polynomial (parent.point lower) source.owner (parent.point upper) target.owner :=
  let left : Endpoint := ⟨parameterAt parent.left parent.request lower,
    PreparedSheetContinuation.parameterAt_inside parent.left parent.request parent.ordered lower lowerInside⟩
  let right : Endpoint := ⟨parameterAt parent.left parent.request upper,
    PreparedSheetContinuation.parameterAt_inside parent.left parent.request parent.ordered upper upperInside⟩
  have firstLeft := (PreparedSheetContinuation.parameterAt_between parent.left parent.request parent.ordered
    lower lowerInside).1
  have rightLast := (PreparedSheetContinuation.parameterAt_between parent.left parent.request parent.ordered
    upper upperInside).2
  have endpoints : left.parameter ≤ right.parameter := queryParameters_ordered parent ordered
  let link := linkWithin (cached := parent.cached) budget parent.within diameter movement left right
    firstLeft endpoints rightLast source.direct target.direct source.direct_refines target.direct_refines
  let direct : OwnerPath curve.polynomial (parent.segment.pointAt left.parameter) source.direct
      (parent.segment.pointAt right.parameter) target.direct :=
    .cons link (.nil (parent.segment.pointAt right.parameter) target.direct)
  have leftPoint : parent.segment.pointAt left.parameter = parent.point lower :=
    PreparedSheetContinuation.pointAt_parameterAt parent.segment parent.within parent.left parent.request lower
  have rightPoint : parent.segment.pointAt right.parameter = parent.point upper :=
    PreparedSheetContinuation.pointAt_parameterAt parent.segment parent.within parent.left parent.request upper
  direct.castEndpoints leftPoint rightPoint
    (castOwnerParameter_heq (parent.directQueryParameter_eq lower) source.direct).symm
    (castOwnerParameter_heq (parent.directQueryParameter_eq upper) target.direct).symm

/-- The crop keeps one ordered target occurrence even when the supplied fractions or physical points coincide. -/
theorem queryPath_vertices {genus : Nat} {curve : HyperellipticCurve genus}
    {differential : Differential genus} (parent : PreparedEdge curve differential) {first last : Endpoint}
    (budget : PreparedTraceBudget parent.segment first last)
    (diameter : parent.request.rootDiameter ≤ budget.rootDiameter)
    (movement : ClearSheetContinuation.variationBound parent.segment parent.left.parameter
      parent.request.endpoint.parameter ≤ budget.movementBudget)
    (lower upper : Fraction.Rational) (lowerInside : 0 ≤ lower ∧ lower ≤ 1)
    (upperInside : 0 ≤ upper ∧ upper ≤ 1) (ordered : lower ≤ upper)
    (source : PreparedEdge.Query parent lower lowerInside) (target : PreparedEdge.Query parent upper upperInside) :
    (queryPath parent budget diameter movement lower upper lowerInside upperInside ordered source target).vertices =
      [parent.point upper] := by
  unfold queryPath
  dsimp only
  exact (OwnerPath.castEndpoints_vertices _ _ _ _ _).trans (congrArg (fun point : Canonical => [point])
    (PreparedSheetContinuation.pointAt_parameterAt parent.segment parent.within parent.left parent.request upper))

/-- Reverse the exact accepted crop between its two original query Owners.

The same original accepted bounds build the forward link and its genuine
reverse operation. The reversed link retains both original reading floors
and uses the proved backwards variation. Its one target is the supplied
lower query, even when the fractions coincide.
-/
def queryPathReverse {genus : Nat} {curve : HyperellipticCurve genus} {differential : Differential genus}
    (parent : PreparedEdge curve differential) {first last : Endpoint}
    (budget : PreparedTraceBudget parent.segment first last)
    (diameter : parent.request.rootDiameter ≤ budget.rootDiameter)
    (movement : ClearSheetContinuation.variationBound parent.segment parent.left.parameter
      parent.request.endpoint.parameter ≤ budget.movementBudget)
    (lower upper : Fraction.Rational) (lowerInside : 0 ≤ lower ∧ lower ≤ 1)
    (upperInside : 0 ≤ upper ∧ upper ≤ 1) (ordered : lower ≤ upper)
    (source : PreparedEdge.Query parent lower lowerInside) (target : PreparedEdge.Query parent upper upperInside) :
    OwnerPath curve.polynomial (parent.point upper) target.owner (parent.point lower) source.owner :=
  let left : Endpoint := ⟨parameterAt parent.left parent.request lower,
    PreparedSheetContinuation.parameterAt_inside parent.left parent.request parent.ordered lower lowerInside⟩
  let right : Endpoint := ⟨parameterAt parent.left parent.request upper,
    PreparedSheetContinuation.parameterAt_inside parent.left parent.request parent.ordered upper upperInside⟩
  have firstLeft := (PreparedSheetContinuation.parameterAt_between parent.left parent.request parent.ordered
    lower lowerInside).1
  have rightLast := (PreparedSheetContinuation.parameterAt_between parent.left parent.request parent.ordered
    upper upperInside).2
  have endpoints : left.parameter ≤ right.parameter := queryParameters_ordered parent ordered
  let link := linkWithin (cached := parent.cached) budget parent.within diameter movement left right
    firstLeft endpoints rightLast source.direct target.direct source.direct_refines target.direct_refines
  let reverse := linkWithinReverseData (cached := parent.cached) budget parent.within diameter movement left right
    firstLeft endpoints rightLast source.direct target.direct source.direct_refines target.direct_refines
  let direct : OwnerPath curve.polynomial (parent.segment.pointAt right.parameter) target.direct
      (parent.segment.pointAt left.parameter) source.direct :=
    .cons (OwnerLink.reverse link reverse) (.nil (parent.segment.pointAt left.parameter) source.direct)
  have leftPoint : parent.segment.pointAt left.parameter = parent.point lower :=
    PreparedSheetContinuation.pointAt_parameterAt parent.segment parent.within parent.left parent.request lower
  have rightPoint : parent.segment.pointAt right.parameter = parent.point upper :=
    PreparedSheetContinuation.pointAt_parameterAt parent.segment parent.within parent.left parent.request upper
  direct.castEndpoints rightPoint leftPoint
    (castOwnerParameter_heq (parent.directQueryParameter_eq upper) target.direct).symm
    (castOwnerParameter_heq (parent.directQueryParameter_eq lower) source.direct).symm

/-- The genuine reversed crop retains its one literal lower query occurrence. -/
theorem queryPathReverse_vertices {genus : Nat} {curve : HyperellipticCurve genus}
    {differential : Differential genus} (parent : PreparedEdge curve differential) {first last : Endpoint}
    (budget : PreparedTraceBudget parent.segment first last)
    (diameter : parent.request.rootDiameter ≤ budget.rootDiameter)
    (movement : ClearSheetContinuation.variationBound parent.segment parent.left.parameter
      parent.request.endpoint.parameter ≤ budget.movementBudget)
    (lower upper : Fraction.Rational) (lowerInside : 0 ≤ lower ∧ lower ≤ 1)
    (upperInside : 0 ≤ upper ∧ upper ≤ 1) (ordered : lower ≤ upper)
    (source : PreparedEdge.Query parent lower lowerInside) (target : PreparedEdge.Query parent upper upperInside) :
    (queryPathReverse parent budget diameter movement lower upper lowerInside upperInside ordered source
      target).vertices = [parent.point lower] := by
  unfold queryPathReverse
  dsimp only
  exact (OwnerPath.castEndpoints_vertices _ _ _ _ _).trans (congrArg (fun point : Canonical => [point])
    (PreparedSheetContinuation.pointAt_parameterAt parent.segment parent.within parent.left parent.request lower))

/-- Construct the crop once on two actual Queries and derive both unchanged Point comparisons from their LocalRequest.

The original query refinements and Point seed refinements pay the signed
endpoint relations. Both Point Owners remain distinct from the query
Owners. No endpoint relation, primitive normalization or new query/Point
execution is a premise or performed by this operation.
-/
def queryPoints {genus count : Nat} {curve : HyperellipticCurve genus} {differential : Differential genus}
    {target : Fraction.Rational} (parent : CenteredEdge curve differential) {first last : Endpoint}
    (budget : PreparedTraceBudget parent.edge.segment first last)
    (diameter : parent.edge.request.rootDiameter ≤ budget.rootDiameter)
    (movement : ClearSheetContinuation.variationBound parent.edge.segment parent.edge.left.parameter
      parent.edge.request.endpoint.parameter ≤ budget.movementBudget)
    (lower upper : Fraction.Rational) (lowerInside : 0 ≤ lower ∧ lower ≤ 1)
    (upperInside : 0 ≤ upper ∧ upper ≤ 1) (ordered : lower ≤ upper)
    (source : PreparedEdge.Query parent.edge lower lowerInside)
    (finish : PreparedEdge.Query parent.edge upper upperInside)
    (request : LocalRequest parent count target)
    (sourceSample : ContinuedNeighborhood.Point request.neighborhood (parent.edge.point lower))
    (finishSample : ContinuedNeighborhood.Point request.neighborhood (parent.edge.point upper)) :
    OwnerPath curve.polynomial (parent.edge.point lower) source.owner (parent.edge.point upper) finish.owner ×
      NamedEquivalent (ownerName source.owner) sourceSample.certificate.value.name ×
      NamedEquivalent (ownerName finish.owner) finishSample.certificate.value.name :=
  let path := queryPath parent.edge budget diameter movement lower upper lowerInside upperInside ordered source finish
  let sourceEquivalent := NamedEquivalent.transport source.name_eq rfl
    (request.retainedQueryEquivalent lower lowerInside source rfl (request.point_inside lowerInside) sourceSample)
  let finishEquivalent := NamedEquivalent.transport finish.name_eq rfl
    (request.retainedQueryEquivalent upper upperInside finish rfl (request.point_inside upperInside) finishSample)
  ⟨path, sourceEquivalent, finishEquivalent⟩

end Purelib.Roots.Continuation.PreparedTraceEdges.PreparedTraceBudget

end
