module

public import Purelib.Curves.Superelliptic.Infinity.Sampling.Payments
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Normalization
import Purelib.Data.List.DependentProduct
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Tactic.Ring

/-! # Component preservation inside a retained paid target edge -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentSampling

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors
  (Occurrence)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (Endpoint ParameterEdge)

/-- The original consecutive word covers a clock between its first and final endpoints.

The chosen edge begins at the supplied first point or at an actual
bounded target ordinal; no scalar equality identifies two target owners.
-/
private theorem clock_edge (time : Rational) :
    (first : Endpoint) → (targets : List Endpoint) →
    targets ≠ [] → first.parameter ≤ time →
    time ≤ (Subdivision.finalTarget first targets).parameter →
    ∃ edge : ParameterEdge, edge ∈ Subdivision.parameterEdgesFrom first targets ∧
      edge.left.parameter ≤ time ∧ time ≤ edge.right.parameter ∧
      (edge.left = first ∨ ∃ index : Fin targets.length, edge.left = targets.get index)
  | _first, [], nonempty, _after, _before => (nonempty rfl).elim
  | first, target :: tail, _nonempty, after, before => by
    by_cases early : time ≤ target.parameter
    · exact ⟨⟨first, target⟩, List.mem_cons_self, after, early, Or.inl rfl⟩
    · have later : target.parameter ≤ time := (Arithmetic.lt_of_not_ge_direct early).le
      have someTail : tail ≠ [] := by
        intro empty
        subst tail
        exact early before
      rcases clock_edge time target tail someTail later before with ⟨edge, member, lower, upper, atStart⟩
      refine ⟨edge, List.mem_cons_of_mem _ member, lower, upper, Or.inr ?_⟩
      rcases atStart with start | ⟨index, read⟩
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, start⟩
      · exact ⟨index.succ, read⟩

/-- The signed scalar displacement to an internal clock is bounded by the full signed edge displacement. -/
private theorem clock_span (edge : ParameterEdge) (time : Rational)
    (after : edge.left.parameter ≤ time) (before : time ≤ edge.right.parameter) :
    (edge.left.parameter - time) ^ 2 ≤ (edge.left.parameter - edge.right.parameter) ^ 2 := by
  have difference : time - edge.left.parameter ≤ edge.right.parameter - edge.left.parameter :=
    Arithmetic.sub_le_sub_direct before (Basic.le_refl _)
  have square := Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct after) difference 2
  exact (show (edge.left.parameter - time) ^ 2 = (time - edge.left.parameter) ^ 2 by ring1).trans_le
    (square.trans_eq (by ring1))

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat}
  {widths : Option (List Rational)} {payment : OuterRadius retained widths} {powers : LeadingPowers charts}

/-- A new Point at any unit clock stays in its actual paid signed source's original component.

The original dyadic word supplies the left source or target and its
retained normalization. Only the new Point requires its own comparison.
The separating branch supplies exactly the component proof for its paid
scalar movement, which also applies inside the selected edge.
-/
public theorem clock_component
    (sampling : ComponentSampling saved powers source coordinates sheet initial)
    (movement : PowerPayments powers movementStart)
    (anchor : ComponentPoint saved payment source coordinates sheet requested .first)
    (targets : List Endpoint)
    (word : targets = Subdivision.dyadicTargets sampling.stage .first .last)
    (entries : PointEntries (payment := payment) (requested := requested) targets)
    (firstPayment : PointPayment movement sampling anchor)
    (payments : PointPayments movement sampling targets entries)
    (targetComponent : ∀ index : Fin targets.length,
      (Purelib.Data.List.DependentProduct.get targets entries index).component = anchor.component)
    (compare :
      ∀ {left right : Endpoint}
        (first : ComponentPoint saved payment source coordinates sheet requested left)
        (last : ComponentPoint saved payment source coordinates sheet requested right),
      (left.parameter - right.parameter) ^ 2 ≤ quarterRadius 1 sampling.stage →
      ComponentPoint.NormalizationComparison sampling movement first →
      ComponentPoint.NormalizationComparison sampling movement last → first.component = last.component)
    {endpoint : Endpoint} (point : ComponentPoint saved payment source coordinates sheet requested endpoint) :
    point.component = anchor.component := by
  have nonempty : targets ≠ [] := by
    intro empty
    have length : targets.length = 2 ^ sampling.stage :=
      (congrArg List.length word).trans (Subdivision.dyadicTargets_length sampling.stage .first .last)
    rw [empty] at length
    exact Nat.ne_of_gt (Nat.two_pow_pos sampling.stage) length.symm
  have terminal : Subdivision.finalTarget .first targets = .last :=
    (congrArg (Subdivision.finalTarget .first) word).trans
      (Subdivision.dyadicTargets_finalTarget sampling.stage .first .last)
  have upper : endpoint.parameter ≤ (Subdivision.finalTarget .first targets).parameter :=
    endpoint.inside.2.trans_eq (congrArg Endpoint.parameter terminal).symm
  rcases clock_edge endpoint.parameter .first targets nonempty endpoint.inside.1 upper with
    ⟨edge, onWord, lower, upper, left⟩
  have edges := (congrArg (Subdivision.parameterEdgesFrom .first) word).trans
    (Subdivision.parameterEdgesFrom_dyadicTargets sampling.stage .first .last)
  have member : edge ∈ Subdivision.dyadicEdges sampling.stage .first .last :=
    Eq.mp (congrArg (fun edges : List ParameterEdge => edge ∈ edges) edges) onWord
  let step : sampling.Step := ⟨edge, member⟩
  have span := (clock_span edge endpoint.parameter lower upper).trans_eq (sampling.step_displacement step)
  let pointPayment := preparePointPayment movement sampling point
  rcases left with first | ⟨index, read⟩
  · have distance : ((.first : Endpoint).parameter - endpoint.parameter) ^ 2 ≤ quarterRadius 1 sampling.stage :=
      Eq.mp (congrArg (fun left : Endpoint =>
        (left.parameter - endpoint.parameter) ^ 2 ≤ quarterRadius 1 sampling.stage) first) span
    exact (compare anchor point distance firstPayment pointPayment).symm
  · let previous := Purelib.Data.List.DependentProduct.get targets entries index
    let previousPayment := Purelib.Data.List.DependentProduct.get targets payments index
    have distance : ((targets.get index).parameter - endpoint.parameter) ^ 2 ≤ quarterRadius 1 sampling.stage :=
      Eq.mp (congrArg (fun left : Endpoint =>
        (left.parameter - endpoint.parameter) ^ 2 ≤ quarterRadius 1 sampling.stage) read) span
    exact (compare previous point distance previousPayment pointPayment).symm.trans (targetComponent index)

end BoundaryGrid.ComponentSampling
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
