module

public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Word
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.InteriorCut
import Purelib.Curves.Superelliptic.Infinity.Sampling.BranchPayments
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.Nat.Order
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation

/-!
# Paid subspans of one original signed parameter word

The actual degree search and selected dyadic depth bound every original
edge's quadratic coefficient times its exact squared width. The stronger
quadratic bound pays subspans with a genuinely new left endpoint.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentSampling.PaidVertices

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Gaussian.Power.Bounds (inverseSlope_nonnegative)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat} {degree : Nat.Positive.RootDegree}
  {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
    (saved.framed.bank.radius ^ 2)⁻¹ degree}

local notation "firstEndpoint" => Subdivision.Endpoint.first
local notation "lastEndpoint" => Subdivision.Endpoint.last

/-- One actual edge of the retained target word pays both original displacement ceilings.

The retained degree search and chosen depth supply the same allowance
used by the original transport. The actual word equality identifies
this edge within that same dyadic preparation.
-/
private theorem edge_quadratic_paid
    (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget)
    (edge : Subdivision.ParameterEdge)
    (member : edge ∈ Subdivision.parameterEdgesFrom firstEndpoint (targets radius branch vertices)) :
    vertices.variation.val * (edge.left.parameter - edge.right.parameter) ^ 2 <
      min budget.bound vertices.native.allowance := by
  let coefficient := vertices.variation.val
  let homotopy := vertices.homotopyPayment
  let native := vertices.native
  let search := vertices.qDepth
  let floor := vertices.floor
  let sampling := vertices.sampling
  let depth := ComponentSampling.selectedDepth radius branch floor.val sampling
  have qFloor : search.stage ≤ floor.val :=
    (Nat.Order.le_max_left search.stage (homotopy.clocks.stage + homotopy.clocks.stage)).trans_eq floor.property.symm
  have qDepth : search.stage ≤ depth :=
    qFloor.trans (ComponentSampling.selectedDepth_lower radius branch floor.val sampling)
  have ceiling : quarterRadius (coefficient * ((0 : Rational) - 1) ^ 2) depth <
      min budget.bound native.allowance :=
    search.later_accurate qDepth
  have word : targets radius branch vertices = Subdivision.dyadicTargets depth firstEndpoint lastEndpoint :=
    vertices.word.property
  have edges : Subdivision.parameterEdgesFrom firstEndpoint (targets radius branch vertices) =
      Subdivision.dyadicEdges depth firstEndpoint lastEndpoint :=
    (congrArg (Subdivision.parameterEdgesFrom firstEndpoint) word).trans
      (Subdivision.parameterEdgesFrom_dyadicTargets depth firstEndpoint lastEndpoint)
  have original : edge ∈ Subdivision.dyadicEdges depth firstEndpoint lastEndpoint :=
    Eq.mp (congrArg (fun edges : List Subdivision.ParameterEdge => edge ∈ edges) edges) member
  have width := Subdivision.dyadicEdges_displacement depth firstEndpoint lastEndpoint original
  calc
    _ = coefficient * quarterRadius (((0 : Rational) - 1) ^ 2) depth := congrArg (coefficient * ·) width
    _ = quarterRadius (coefficient * ((0 : Rational) - 1) ^ 2) depth :=
      (congrArg (coefficient * ·) (quarterRadius_eq_mul_pow _ depth)).trans
        ((Rat.Fraction.Field.mul_assoc _ _ _).symm.trans (quarterRadius_eq_mul_pow _ depth).symm)
    _ < min budget.bound native.allowance := ceiling

/-- One actual edge of the retained target word pays its exact quadratic displacement. -/
theorem edge_quadratic_small
    (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget)
    (edge : Subdivision.ParameterEdge)
    (member : edge ∈ Subdivision.parameterEdgesFrom firstEndpoint (targets radius branch vertices)) :
    vertices.variation.val * (edge.left.parameter - edge.right.parameter) ^ 2 < budget.bound :=
  (edge_quadratic_paid radius branch vertices edge member).trans_le (Basic.min_le_left _ _)

/-- The retained affine reciprocal variation coefficient is nonnegative. -/
theorem coefficient_nonnegative
    (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    0 ≤ vertices.variation.val :=
  Eq.mpr (congrArg (fun value : Rational => 0 ≤ value) vertices.variation.property)
    (Arithmetic.mul_nonneg_direct
      (inverseSlope_nonnegative saved.framed.bank.ambient.normSqBound_nonneg
        (Arithmetic.pow_pos_direct saved.framed.bank.radius_positive 2) 1)
      (normSq_nonneg ((saved.occurrences.get source).key.2 - (saved.occurrences.get source).key.1)))

/-- The signed source's actual reciprocal program satisfies the retained variation bound. -/
theorem parameter_variation
    (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget)
    (firstTime lastTime : Rational) (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1)
    (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    normSq (vertices.parameter.val firstTime - vertices.parameter.val lastTime) ≤
      vertices.variation.val * (firstTime - lastTime) ^ 2 := by
  let parameter := vertices.parameter
  let coefficient := vertices.variation
  exact (congrArg₂ (fun first last : Canonical => normSq (first - last))
    (parameter.property firstTime) (parameter.property lastTime)).trans_le
      ((saved.occurrences.reciprocal_variation source firstUnit lastUnit).trans_eq
        (congrArg (fun value : Rational => value * (firstTime - lastTime) ^ 2) coefficient.property.symm))

/-- An ordered subspan of an actual paid edge inherits its original reciprocal image allowance.

The possibly new left endpoint uses the same signed affine occurrence
and actual reciprocal program. No new movement coefficient or numerical
search is introduced.
-/
theorem subspan_imageSmall
    (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget)
    (edge : Subdivision.ParameterEdge)
    (member : edge ∈ Subdivision.parameterEdgesFrom firstEndpoint (targets radius branch vertices))
    {first last : Subdivision.Endpoint}
    (leftInside : edge.left.parameter ≤ first.parameter) (rightInside : last.parameter ≤ edge.right.parameter) :
    ParameterBudget.ImageSmall budget vertices.parameter.val first last :=
  ParameterBudget.ImageSmall.subspan_of_quadratic
    (coefficient_nonnegative radius branch vertices) (parameter_variation radius branch vertices)
    (edge_quadratic_small radius branch vertices edge member) leftInside rightInside

/-- An ordered subspan of the retained edge inherits the original native displacement allowance.

The strict bound comes from the same q search at the original selected
depth. It pays the native comparison of the original signed Points at
the subspan clocks, even when the target is a genuinely new cut.
-/
theorem subspan_native_displacement
    (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget)
    (edge : Subdivision.ParameterEdge)
    (member : edge ∈ Subdivision.parameterEdgesFrom firstEndpoint (targets radius branch vertices))
    {first last : Subdivision.Endpoint}
    (leftInside : edge.left.parameter ≤ first.parameter) (ordered : first.parameter ≤ last.parameter)
    (rightInside : last.parameter ≤ edge.right.parameter) :
    normSq (vertices.parameter.val first.parameter - vertices.parameter.val last.parameter) <
      vertices.native.allowance :=
  (ParameterBudget.ImageSmall.subspan_displacement_le
    (coefficient_nonnegative radius branch vertices) (parameter_variation radius branch vertices)
    (left := edge.left) (right := edge.right) (first := first) (last := last) leftInside ordered rightInside).trans_lt
    ((edge_quadratic_paid radius branch vertices edge member).trans_le (Basic.min_le_right _ _))

end BoundaryGrid.ComponentSampling.PaidVertices
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
