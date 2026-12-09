module

import Purelib.Curves.Superelliptic.Infinity.PaidVertices.InteriorCuts

public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.NativeCuts
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.TracePayment.Edges
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.CoordinateTarget
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.InteriorCut

/-! # Coordinate inverse output at an original signed interior cut -/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentSampling.PaidVertices

open Purelib.Data
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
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

variable (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
  (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
    (sheet := sheet) radius branch initial requested degree budget)

local notation "anchorPoint" => anchor radius branch vertices
local notation "anchorDegree" => degree_read radius branch vertices
local notation "paidParameter" => parameterAt radius branch vertices
local notation "parameterRead" => parameter_read radius branch vertices
local notation "parameterLower" => ComponentPoint.parameter_lower paidParameter parameterRead

/-- Evaluate the same prepared native inverse at the actual signed interior cut.

The retained trace edge supplies its signed Point and original prepared
source fibre. The one interior q-entry supplies the target Point and
fibre. The original reciprocal allowance pays the incoming move, and
the finer coordinate bound pays its inverse samples at this exact clock.
-/
def prepareInteriorCoordinateTarget
    (edge : Subdivision.ParameterEdge)
    (member : edge ∈ Subdivision.parameterEdgesFrom Subdivision.Endpoint.first (targets radius branch vertices))
    {allowance : Rational}
    (row : ComponentPoint.TracePayment.Edge anchorPoint anchorDegree budget paidParameter parameterRead
      parameterLower allowance edge)
    {middle : Subdivision.Endpoint}
    (inside : ComponentPoint.QEntry (saved := saved) (payment := radius.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget paidParameter parameterRead middle)
    (before : edge.left.parameter < middle.parameter) (after : middle.parameter < edge.right.parameter)
    (inverse : ParameterBudget.FibreAt.Coordinates row.sourceFibre.val)
    (small : normSq (paidParameter middle.parameter - paidParameter edge.left.parameter) ≤ inverse.radius ^ 2) :
    (output : GeometricApproximation) × NamedEquivalent output.toApproximation.toNamed
      inside.1.boundaryParameter.toApproximation.toNamed := by
  let sourceFibre := row.sourceFibre.val
  have image : ParameterBudget.ImageSmall budget paidParameter edge.left middle :=
    subspan_imageSmall radius branch vertices edge member (Basic.le_refl _) after.le
  let move := ParameterBudget.Trace.moveTo sourceFibre inside.2.val before.le image
  let comparison := prepareInteriorNativeStepAtClock radius branch vertices edge member row.first sourceFibre
    row.sourceFibre.property inside before after move
  exact comparison.prepareCoordinateTarget (parameter_eq := parameterRead) inside.original inverse small

end BoundaryGrid.ComponentSampling.PaidVertices
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
