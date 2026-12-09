module

public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Transport
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeTransport
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterTransport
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
# Native transport retained by a paid vertex word

The original parameter transport supplies the indices of the same saved
native steps and endpoint agreement.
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

/-- The exact native-step field over the same stored endpoint Points and parameter transport.

The alias keeps the original word, entries, allowance and transport as
its indices. It adds no endpoint, comparison, step bank or owner.
-/
@[expose] public def NativeTransport
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :=
  ComponentPoint.NativeTransport vertices.endpoints.val.1 degree (degree_read radius branch vertices)
    vertices.endpoints.val.2 budget vertices.parameter.val (parameter_read radius branch vertices)
    vertices.word.val vertices.entries.val
    (min budget.bound vertices.native.allowance) (transport radius branch vertices)

/-- Read the same complete native-step bank and its scalar endpoint readbacks. -/
@[expose] public def nativeTransport
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) : NativeTransport radius branch vertices :=
  vertices.transportTail.2.2.1

/-- The ordered endpoint comparisons indexed by the original stored native transport.

The complete paid word supplies its exact native step bank and the
original comparison starts used to prepare the corresponding trace.
-/
@[expose] public def NativeChords
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) : Type _ :=
  let actual : Transport radius branch vertices := transport radius branch vertices
  let native : NativeTransport radius branch vertices := nativeTransport radius branch vertices
  ComponentPoint.NativeTransport.ChordSpine vertices.endpoints.val.1 degree (degree_read radius branch vertices)
    vertices.endpoints.val.2 budget vertices.parameter.val (parameter_read radius branch vertices)
    vertices.word.val vertices.entries.val
    (min budget.bound vertices.native.allowance) actual native
    vertices.native.allowance requested initial initial requested

end PaidVertices

end ComponentSampling

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
