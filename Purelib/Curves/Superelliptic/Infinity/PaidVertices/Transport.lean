module

public import Purelib.Curves.Superelliptic.Infinity.PaidVertices
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterTransport
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Nat.Positive
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.Riemann.Branches.ClearSheetContinuation

/-!
# Parameter transport readbacks of a paid vertex word

The endpoint degree and occurrence equation identify the original
parameter transport and its retained endpoint action.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Power.Bounds
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Approximation.Rational.Geometric
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources

namespace ComponentSampling

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat}

namespace PaidVertices

variable (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
  {degree : Nat.Positive.RootDegree}
  {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
    (saved.framed.bank.radius ^ 2)⁻¹ degree}

/-- Read the same source-degree equality from the supplied paid word. -/
public theorem degree_read
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    vertices.endpoints.val.1.roots.degree.val = degree := vertices.endpoints.property

/-- Read the same reciprocal-parameter equation from the supplied paid word. -/
public theorem parameter_read
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    ∀ time, vertices.parameter.val time = ((saved.occurrences.get source).point time)⁻¹ :=
  vertices.parameter.property

/-- The exact parameter-transport field type over the same retained paid word. -/
@[expose] public def Transport
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :=
  ComponentPoint.ParameterTransport vertices.endpoints.val.1 vertices.endpoints.val.2 degree
    (degree_read radius branch vertices) budget
    vertices.parameter.val (parameter_read radius branch vertices)
    vertices.word.val vertices.entries.val
    (min budget.bound vertices.native.allowance)

/-- Read the complete original parameter transport already stored beside this same paid Point word. -/
@[expose] public def transport
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) : Transport radius branch vertices :=
  vertices.transportTail.1

/-- Read the same complete q endpoint action through its original parameter-transport owner. -/
@[expose] public def matching
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) : Fin.Bijection degree.value degree.value :=
  ComponentPoint.ParameterTransport.matching (transport radius branch vertices)

end PaidVertices

end ComponentSampling

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
