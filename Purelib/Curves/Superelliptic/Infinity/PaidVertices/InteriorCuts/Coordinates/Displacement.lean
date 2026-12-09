module

public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.InteriorCuts.Coordinates
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Moves
import Purelib.Data.Gaussian.Norm.Bounds

/-! # Inverse-coordinate displacements at the original signed subdivision positions -/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentSampling.PaidVertices

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_symm)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Basic (le_trans)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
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

/-- Reverse a paid displacement after weakening its original rational ceiling. -/
private theorem reverseBound {anchor target : Canonical} {ceiling limit : Rational}
    (paid : normSq (anchor - target) ≤ ceiling) (small : ceiling ≤ limit) :
    normSq (target - anchor) ≤ limit :=
  (congrArg (fun value : Rational => value ≤ limit) (normSq_sub_symm anchor target)).mp
    (le_trans paid small)

variable (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
  (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
    (sheet := sheet) radius branch initial requested degree budget)

/-- Every clock on a selected original subedge pays the inverse displacement from its left vertex.

The bound reads the same ordered dyadic target occurrence and reciprocal
program as the selected depth. It is uniform in the clock and pays the
retained inverse bank's common squared radius.
-/
theorem coordinateDisplacement_le (selected : CoordinateDepth radius branch vertices)
    (targets : List Subdivision.Endpoint)
    (word : targets = Subdivision.dyadicTargets selected.stage firstEndpoint lastEndpoint)
    (index : Fin targets.length) (time : Rational) :
    let endpoints := firstEndpoint :: targets
    let left := (endpoints[index.castSucc.val]'index.castSucc.isLt).parameter
    let right := (endpoints[index.succ.val]'index.succ.isLt).parameter
    left ≤ time → time ≤ right →
      normSq (vertices.parameter.val time - vertices.parameter.val left) ≤ budget.coordinateRadius ^ 2 := by
  intro endpoints first _last lower upper
  let parameterAt : Rational → Canonical := vertices.parameter.val
  let ceiling : Rational := selected.allowance
  have stored : ParameterBudget.TargetsBounded parameterAt ceiling firstEndpoint targets :=
    Eq.mpr (congrArg (ParameterBudget.TargetsBounded parameterAt ceiling firstEndpoint) word)
      (coordinateTargets_paid radius branch vertices selected)
  have localBound : normSq (parameterAt first - parameterAt time) ≤ ceiling :=
    (ParameterBudget.TargetsBounded.consecutive parameterAt ceiling firstEndpoint targets stored index).2
      time lower upper
  have allowance : ceiling ≤ budget.coordinateRadius ^ 2 := selected.accurate.le
  exact reverseBound (anchor := parameterAt first) (target := parameterAt time) localBound allowance

end BoundaryGrid.ComponentSampling.PaidVertices
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
