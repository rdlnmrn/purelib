module

public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Points
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Endpoints
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation.Words
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Refinement
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointWord
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Parameter.Retag
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Terminal

import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Refinement.Images

/-! # The original paid endpoints of a retained spatial child -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentSampling.PaidVertices

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat}
  (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
  {degree : Nat.Positive.RootDegree}
  {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
    (saved.framed.bank.radius ^ 2)⁻¹ degree}
  (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
    (sheet := sheet) radius branch initial requested degree budget)
  (intervals : List Subdivision.ParameterEdge) {spatialDepth : Nat}
  (intervalsRead : intervals = Subdivision.dyadicEdges spatialDepth .first .last)
  (additional : Nat) (depthRead : depth radius branch vertices = spatialDepth + additional)

open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision
  (Endpoint EndpointWord dyadicEdges dyadicTargets)

/-- The last ordinal of the normalized unit target word. -/
private def terminalTarget (depth : Nat) : Fin (dyadicTargets depth .first .last).length :=
  let width := 2 ^ depth
  have bound : width - 1 < width := Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
  ⟨width - 1, bound.trans_eq (Subdivision.dyadicTargets_length depth .first .last).symm⟩

/-- The original last target has the terminal unit clock. -/
private theorem terminalTarget_eq (depth : Nat) :
    (dyadicTargets depth .first .last).get (terminalTarget depth) = Endpoint.last := by
  let word : EndpointWord depth .first .last := ⟨Endpoint.first :: dyadicTargets depth .first .last, rfl⟩
  let index := terminalTarget depth
  have count : index.val + 1 = (dyadicTargets depth .first .last).length :=
    (Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0 < (2 : Nat))))).trans
      (Subdivision.dyadicTargets_length depth .first .last).symm
  let selected : Fin word.val.length := ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩
  have selectedLast : selected = word.last := Fin.ext count
  exact (congrArg word.get selectedLast).trans word.get_last

/-- The normalized terminal clock selects the original paid parameter at the child's right endpoint. -/
private theorem refinedTerminal_eq (child : Fin intervals.length) :
    let index := refinedTargetIndex radius branch vertices intervals intervalsRead additional depthRead
      child (terminalTarget additional)
    (targets radius branch vertices).get index = (intervals.get child).right := by
  let edge := intervals.get child
  let normalized := terminalTarget additional
  have retained := refinedTarget_eq radius branch vertices intervals intervalsRead additional depthRead child normalized
  have terminal := congrArg (fun point : Endpoint => edge.interpolate point.parameter point.inside)
    (terminalTarget_eq additional)
  exact retained.trans (terminal.trans (edge.interpolate_one _))

/-- The scalar terminal ordinal is the same original position in the normalized target block. -/
private theorem terminalOrdinal_eq (child : Fin intervals.length) :
    2 ^ additional * child.val + (2 ^ additional - 1) =
      (refinedTargetIndex radius branch vertices intervals intervalsRead additional depthRead
        child (terminalTarget additional)).val :=
  (congrArg (fun width : Nat => width * child.val + (2 ^ additional - 1))
    (Subdivision.dyadicTargets_length additional .first .last).symm).trans
    (refinedTargetIndex_val radius branch vertices intervals intervalsRead additional depthRead
      child (terminalTarget additional)).symm

/-- Read the original bounded target ordinal of the right endpoint of a spatial child.

The index is the last original target in that child's normalized block.
Its executable value uses the same scalar count as the terminal Point lookup.
-/
public def rightEndpointIndex (child : Fin intervals.length) : Fin (targets radius branch vertices).length :=
  let width := 2 ^ additional
  let native := refinedTargetIndex radius branch vertices intervals intervalsRead additional depthRead
    child (terminalTarget additional)
  let ordinal := terminalOrdinal_eq radius branch vertices intervals intervalsRead additional depthRead child
  ⟨width * child.val + (width - 1), ordinal.trans_lt native.isLt⟩

/-- The actual paid target at the retained right index has the original child's terminal clock. -/
public theorem rightEndpointIndex_clock (child : Fin intervals.length) :
    (targets radius branch vertices).get
      (rightEndpointIndex radius branch vertices intervals intervalsRead additional depthRead child) =
        (intervals.get child).right := by
  let native := refinedTargetIndex radius branch vertices intervals intervalsRead additional depthRead
    child (terminalTarget additional)
  have ordinal := terminalOrdinal_eq radius branch vertices intervals intervalsRead additional depthRead child
  exact (congrArg ((targets radius branch vertices).get) (Fin.ext ordinal : _ = native)).trans
    (refinedTerminal_eq radius branch vertices intervals intervalsRead additional depthRead child)

/-- The child's terminal Point reads the last target from the original paid normalized block.

The indexed lookup reads the complete saved Point and retags only its clock
equality. No interior target is searched for or prepared.
-/
public def rightEndpoint (child : Fin intervals.length) :
    ComponentPoint saved radius.payment source coordinates sheet requested (intervals.get child).right :=
  let index := rightEndpointIndex radius branch vertices intervals intervalsRead additional depthRead child
  let point := targetPoint radius branch vertices index
  point.atParameter (congrArg Endpoint.parameter
    (rightEndpointIndex_clock radius branch vertices intervals intervalsRead additional depthRead child))

include intervalsRead in
/-- The first original spatial child starts at the same initial unit clock. -/
public theorem originalFirst (child : Fin intervals.length) (first : child.val = 0) :
    (intervals.get child).left = Endpoint.first := by
  subst intervals
  cases child with
  | mk index within =>
    change index = 0 at first
    subst index
    exact Subdivision.dyadicEdges_first spatialDepth .first .last within

include intervalsRead in
/-- A spatial child and its original predecessor share the same retained clock. -/
public theorem originalAdjacent (before after : Fin intervals.length) (next : before.val + 1 = after.val) :
    (intervals.get before).right = (intervals.get after).left := by
  subst intervals
  cases after with
  | mk index within =>
    change before.val + 1 = index at next
    subst index
    exact Subdivision.dyadicEdges_adjacent spatialDepth .first .last before.val before.isLt within

/-- The child's initial Point reads the original source or the predecessor's final paid target.

The source and every noninitial endpoint come from the same signed paid
word. The shared clock is transported through the original dyadic adjacency.
-/
public def leftEndpoint (child : Fin intervals.length) :
    ComponentPoint saved radius.payment source coordinates sheet requested (intervals.get child).left :=
  if first : child.val = 0 then
    vertices.endpoints.val.1.atParameter
      (congrArg Endpoint.parameter (originalFirst intervals intervalsRead child first)).symm
  else
    let before : Fin intervals.length :=
      ⟨child.val - 1, (Nat.sub_lt (Nat.zero_lt_of_ne_zero first) (by decide)).trans child.isLt⟩
    let point := rightEndpoint radius branch vertices intervals intervalsRead additional depthRead before
    point.atParameter (congrArg Endpoint.parameter (originalAdjacent intervals intervalsRead before child
      (Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.zero_lt_of_ne_zero first)))))

/-- The native parameter of the right endpoint is the original target at its retained ordinal. -/
public theorem rightEndpoint_refinedParameter (child : Fin intervals.length) :
    let index := rightEndpointIndex radius branch vertices intervals intervalsRead additional depthRead child
    (rightEndpoint radius branch vertices intervals intervalsRead additional depthRead child).boundaryParameter =
      (targetPoint radius branch vertices index).boundaryParameter := by
  unfold rightEndpoint
  dsimp only
  exact ComponentPoint.atParameter_boundaryParameter _ _

/-- The right endpoint index reads the saved child's scalar terminal ordinal. -/
public theorem rightEndpointIndex_val (child : Fin intervals.length) :
    (rightEndpointIndex radius branch vertices intervals intervalsRead additional depthRead child).val =
      2 ^ additional * child.val + (2 ^ additional - 1) := (rfl)

/-- Including the original source position gives the exact terminal ordinal of one spatial clock block. -/
public theorem rightEndpointIndex_succ_val (child : Fin intervals.length) :
    (rightEndpointIndex radius branch vertices intervals intervalsRead additional depthRead child).succ.val =
      2 ^ additional * (child.val + 1) := by
  let width := 2 ^ additional
  have positive : 0 < width := Nat.pow_pos (by decide)
  have last := rightEndpointIndex_val radius branch vertices intervals intervalsRead additional depthRead child
  change (rightEndpointIndex radius branch vertices intervals intervalsRead additional depthRead child).val + 1 = _
  exact (congrArg (· + 1) last).trans ((Nat.add_assoc _ _ _).trans
    ((congrArg (width * child.val + ·)
      (Nat.sub_add_cancel (Nat.succ_le_of_lt positive))).trans (Nat.mul_succ _ _).symm))

/-- Consecutive children of the same paid word read one literal endpoint parameter program. -/
public theorem endpointParameter_adjacent (before after : Fin intervals.length) (next : before.val + 1 = after.val) :
    (leftEndpoint radius branch vertices intervals intervalsRead additional depthRead after).boundaryParameter =
      (rightEndpoint radius branch vertices intervals intervalsRead additional depthRead before).boundaryParameter := by
  have afterPositive : 0 < after.val := next ▸ Nat.succ_pos before.val
  unfold leftEndpoint
  rw [dite_eq_right (Nat.ne_of_gt afterPositive)]
  let previous : Fin intervals.length :=
    ⟨after.val - 1, (Nat.sub_lt afterPositive (by decide)).trans after.isLt⟩
  have same : previous = before := Fin.ext (congrArg (· - 1) next.symm)
  let parameter (child : Fin intervals.length) :=
    (rightEndpoint radius branch vertices intervals intervalsRead additional depthRead child).boundaryParameter
  exact (ComponentPoint.atParameter_boundaryParameter _ _).trans (congrArg parameter same)

/-- Consecutive children reuse both literal named images of the same original signed endpoint.

The left observation is the predecessor's paid target at its original
bounded ordinal. Clock transport preserves the paired names, including
the ordinary sheet selected by those original signed source samples.
-/
public theorem endpointImages_adjacent (before after : Fin intervals.length) (next : before.val + 1 = after.val) :
    (leftEndpoint radius branch vertices intervals intervalsRead additional depthRead after).image =
      (rightEndpoint radius branch vertices intervals intervalsRead additional depthRead before).image := by
  have afterPositive : 0 < after.val := next ▸ Nat.succ_pos before.val
  unfold leftEndpoint
  rewrite [dite_eq_right (Nat.ne_of_gt afterPositive)]
  let previous : Fin intervals.length :=
    ⟨after.val - 1, (Nat.sub_lt afterPositive (by decide)).trans after.isLt⟩
  have same : previous = before := Fin.ext (congrArg (· - 1) next.symm)
  let images (child : Fin intervals.length) :=
    (rightEndpoint radius branch vertices intervals intervalsRead additional depthRead child).image
  exact (ComponentPoint.atParameter_image _ _).trans (congrArg images same)

/-- The first child's left parameter is the original saved source program. -/
public theorem leftEndpoint_initialParameter (child : Fin intervals.length) (first : child.val = 0) :
    (leftEndpoint radius branch vertices intervals intervalsRead additional depthRead child).boundaryParameter =
      vertices.endpoints.val.1.boundaryParameter := by
  unfold leftEndpoint
  rw [dite_eq_left first]
  exact ComponentPoint.atParameter_boundaryParameter _ _

/-- The final child's right program is the terminal target of the original paid word. -/
public theorem rightEndpoint_terminalParameter (child : Fin intervals.length)
    (last : child.val + 1 = intervals.length) :
    (rightEndpoint radius branch vertices intervals intervalsRead additional depthRead child).boundaryParameter =
      (targetPoint radius branch vertices (terminalTargetIndex radius branch vertices)).boundaryParameter := by
  let width := 2 ^ additional
  have positive : 0 < width := Nat.pow_pos (by decide)
  have spatial : child.val + 1 = 2 ^ spatialDepth :=
    last.trans ((congrArg List.length intervalsRead).trans (Subdivision.dyadicEdges_length spatialDepth .first .last))
  have count : width * (child.val + 1) = (targets radius branch vertices).length :=
    (congrArg (width * ·) spatial).trans ((Nat.mul_comm _ _).trans
      ((Nat.pow_add 2 spatialDepth additional).symm.trans
        ((congrArg (fun value : Nat => 2 ^ value) depthRead).symm.trans
          ((Subdivision.dyadicTargets_length (depth radius branch vertices) .first .last).symm.trans
            (congrArg List.length (targets_dyadic radius branch vertices)).symm))))
  have next : width * child.val + (width - 1) + 1 = width * (child.val + 1) :=
    (Nat.add_assoc _ _ _).trans ((congrArg (width * child.val + ·)
      (Nat.sub_add_cancel (Nat.succ_le_of_lt positive))).trans (Nat.mul_succ _ _).symm)
  have ordinal : width * child.val + (width - 1) = (terminalTargetIndex radius branch vertices).val :=
    congrArg (· - 1) (next.trans count)
  unfold rightEndpoint
  dsimp only
  apply (ComponentPoint.atParameter_boundaryParameter _ _).trans
  exact congrArg (fun index => (targetPoint radius branch vertices index).boundaryParameter) (Fin.ext ordinal)

end BoundaryGrid.ComponentSampling.PaidVertices
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
