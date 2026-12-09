module

public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Terminal
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Comparison

/-! # Original terminal parameter programs of the paid source word -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentSampling.PaidVertices

open Purelib
open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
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

set_option cleanup.letToHave false in
/-- Compare the separately prepared terminal Point with the terminal target of the original paid word.

The original two image comparisons and the retained component key identify
these boundary programs without requiring the two Point caches to coincide.
-/
public def terminalEndpoint_parameterEquivalent
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    let endpoint := vertices.endpoints.val.2
    let terminal := targetPoint radius branch vertices (terminalTargetIndex radius branch vertices)
    Equivalent endpoint.boundaryParameter.toApproximation terminal.boundaryParameter.toApproximation := by
  let endpoint := vertices.endpoints.val.2
  let index := terminalTargetIndex radius branch vertices
  let terminal := targetPoint radius branch vertices index
  let images := terminalTarget_images radius branch vertices
  have endpointChart : endpoint.component = vertices.endpoints.val.1.component :=
    point_component radius branch vertices endpoint
  have terminalChart : terminal.component = vertices.endpoints.val.1.component :=
    targetPoint_component radius branch vertices index
  exact endpoint.boundaryParametersEquivalent terminal endpointChart terminalChart images.1.symm images.2.symm

end BoundaryGrid.ComponentSampling.PaidVertices
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
