module

public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.NativeCuts
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeSteps.Chords.Movement
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Movement
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.InteriorCuts
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Points
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.InteriorCut

/-! # Observation payment for two retained q fibres of one original native subspan -/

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
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power (Frame)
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

open ComponentPoint.NativeSteps.Chords (movementRate)

set_option cleanup.letToHave false in
/-- Pay the exact q movement on two original paired clocks inside the same retained native edge.

The supplied q entries retain both original Points and their full
fibres. The containing index's old image allowance serves the actual
move between these two clocks, at the original stage-independent rate.
-/
def prepareSubspanMovement
    (edge : Subdivision.ParameterEdge)
    (member : edge ∈ Subdivision.parameterEdgesFrom .first (targets radius branch vertices))
    {firstClock lastClock : Subdivision.Endpoint}
    (first : ComponentPoint.QEntry (saved := saved) (payment := radius.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget (parameterAt radius branch vertices) (parameter_read radius branch vertices) firstClock)
    (last : ComponentPoint.QEntry (saved := saved) (payment := radius.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget (parameterAt radius branch vertices) (parameter_read radius branch vertices) lastClock)
    (before : edge.left.parameter ≤ firstClock.parameter)
    (ordered : firstClock.parameter ≤ lastClock.parameter) (after : lastClock.parameter ≤ edge.right.parameter)
    (error : Rational) (positive : 0 < error) :
    {floor : Nat // ∀ stage, floor ≤ stage →
      normSq (first.1.boundaryParameter.sample stage - last.1.boundaryParameter.sample stage) ≤
        (8 * (movementRate saved source) ^ 2) * (firstClock.parameter - lastClock.parameter) ^ 2
          + 8 * error ^ 2} :=
  let read := parameter_read radius branch vertices
  let small := subspan_imageSmall radius branch vertices edge member before after
  let move := ParameterBudget.Trace.moveTo first.2.val last.2.val ordered small
  let original := ComponentPoint.QEntry.original (parameter_eq := read) first
  let compared := prepareNativeSubspanStepWithChord radius branch vertices edge member
    first.1 first.2.val original last before ordered after move
    (point_component radius branch vertices first.1) (point_component radius branch vertices last.1)
  let degreeRead := degree_read radius branch vertices
  let index := first.1.nativeIndex degree ((first.1.roots.degree_eq vertices.endpoints.val.1.roots).trans degreeRead)
  ComponentPoint.prepareSelectedParameterMovement first.1 last.1 first.2.val last.2.val move index
    (read firstClock.parameter) (read lastClock.parameter) compared.2.val error positive

end BoundaryGrid.ComponentSampling.PaidVertices
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end
