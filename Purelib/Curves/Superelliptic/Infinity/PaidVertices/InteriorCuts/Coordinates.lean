module

import Purelib.Curves.Superelliptic.Infinity.PaidVertices.InteriorCuts
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Word
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field

/-! # Uniform inverse-coordinate depth for the original signed reciprocal word -/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentSampling.PaidVertices

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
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

variable (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
  (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
    (sheet := sheet) radius branch initial requested degree budget)

/-- The retained inverse-radius square fits strictly inside the original transport allowance. -/
private theorem coordinateRadius_sq_lt_bound {lowerBound upperCeiling : Rational}
    {rootDegree : Nat.Positive.RootDegree} (budget : ParameterBudget lowerBound upperCeiling rootDegree) :
    budget.coordinateRadius ^ 2 < budget.bound := by
  let clearance := budget.bound / 4
  let lower := ((lowerBound / 4) / 8)
  let radius := budget.coordinateRadius
  have radiusRead : radius = min (1 / 4) (min clearance lower) := budget.coordinateRadius_eq
  have radiusOne : radius ≤ 1 := radiusRead.trans_le
    ((Basic.min_le_left (1 / 4) (min clearance lower)).trans (show (1 / 4 : Rational) ≤ 1 by decide))
  have radiusClearance : radius ≤ clearance := radiusRead.trans_le
    ((Basic.min_le_right (1 / 4) (min clearance lower)).trans (Basic.min_le_left clearance lower))
  have square : radius ^ 2 ≤ radius :=
    (pow_two radius).trans_le ((Arithmetic.mul_le_mul_of_nonneg_left_direct radiusOne
      budget.coordinateRadius_positive.le).trans_eq (Purelib.Data.Rat.Fraction.Field.mul_one_direct radius))
  have strict : clearance < budget.bound :=
    (Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct budget.bound 4).trans_lt
      ((Arithmetic.mul_lt_mul_of_pos_left_direct budget.bound_positive
        (show (4 : Rational)⁻¹ < 1 by decide)).trans_eq (Purelib.Data.Rat.Fraction.Field.mul_one_direct budget.bound))
  exact square.trans_lt (radiusClearance.trans_lt strict)

/-- The exact scalar refinement request for the saved word's uniform inverse-coordinate radius. -/
@[expose] def CoordinateDepth : Type :=
  Selection (vertices.variation.val * ((0 : Rational) - 1) ^ 2)
    (depth radius branch vertices) (budget.coordinateRadius ^ 2)

/-- Select the dyadic depth paying every inverse-coordinate domain on the original reciprocal path.

The search starts at the existing paid word's actual depth. Its original
reciprocal variation coefficient and the uniformly positive retained
coordinate radius determine the only additional spatial refinement.
-/
def chooseCoordinateDepth : CoordinateDepth radius branch vertices :=
  Selection.build _ (Arithmetic.mul_nonneg_direct (coefficient_nonnegative radius branch vertices)
    (Arithmetic.sq_nonneg_direct _)) (depth radius branch vertices)
    (budget.coordinateRadius ^ 2) (Arithmetic.pow_pos_direct budget.coordinateRadius_positive 2)

/-- The selected dyadic word pays one uniform whole-subinterval bound on the original reciprocal program. -/
theorem coordinateTargets_bounded (selected : CoordinateDepth radius branch vertices) :
    ParameterBudget.TargetsBounded vertices.parameter.val
      (quarterRadius (vertices.variation.val * ((0 : Rational) - 1) ^ 2) selected.stage)
      firstEndpoint (Subdivision.dyadicTargets selected.stage firstEndpoint lastEndpoint) :=
  ParameterBudget.TargetsBounded.dyadic vertices.parameter.val
    vertices.variation.val (coefficient_nonnegative radius branch vertices)
    (parameter_variation radius branch vertices) selected.stage firstEndpoint lastEndpoint (by decide)

/-- Read the selected whole-word bound at the original search's cached rational allowance. -/
theorem coordinateTargets_paid (selected : CoordinateDepth radius branch vertices) :
    ParameterBudget.TargetsBounded vertices.parameter.val selected.allowance
      firstEndpoint (Subdivision.dyadicTargets selected.stage firstEndpoint lastEndpoint) :=
  Eq.mpr (congrArg (fun ceiling => ParameterBudget.TargetsBounded vertices.parameter.val ceiling
      firstEndpoint (Subdivision.dyadicTargets selected.stage firstEndpoint lastEndpoint)) selected.allowance_eq)
    (coordinateTargets_bounded radius branch vertices selected)

/-- The selected whole-word allowance also pays the original strict transport clearance.

This compares the same cached ceiling with the matching budget. The
usual trace builder can consume the finer word and its inverse-coordinate
bounds together.
-/
theorem coordinateTargets_ceiling_lt (selected : CoordinateDepth radius branch vertices) :
    selected.allowance < budget.bound :=
  selected.accurate.trans (coordinateRadius_sq_lt_bound budget)

/-- The finer coordinate edges are the refinements of the exact original retained edges, in order. -/
theorem coordinateEdges_refine (selected : CoordinateDepth radius branch vertices) :
    Subdivision.dyadicEdges selected.stage firstEndpoint lastEndpoint =
      Subdivision.refineDyadicEdges (selected.stage - depth radius branch vertices)
        (Subdivision.parameterEdgesFrom firstEndpoint (targets radius branch vertices)) := by
  let initialDepth := depth radius branch vertices
  let additional := selected.stage - initialDepth
  have full : initialDepth + additional = selected.stage :=
    Nat.add_sub_of_le selected.lower
  have word : targets radius branch vertices =
      Subdivision.dyadicTargets initialDepth firstEndpoint lastEndpoint := targets_dyadic radius branch vertices
  have edges : Subdivision.parameterEdgesFrom firstEndpoint (targets radius branch vertices) =
      Subdivision.dyadicEdges initialDepth firstEndpoint lastEndpoint :=
    (congrArg (Subdivision.parameterEdgesFrom firstEndpoint) word).trans
      (Subdivision.parameterEdgesFrom_dyadicTargets initialDepth firstEndpoint lastEndpoint)
  exact (congrArg (fun value => Subdivision.dyadicEdges value firstEndpoint lastEndpoint) full.symm).trans
    ((Subdivision.dyadicEdges_add initialDepth additional firstEndpoint lastEndpoint).trans
      (congrArg (Subdivision.refineDyadicEdges additional) edges.symm))

end BoundaryGrid.ComponentSampling.PaidVertices
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
