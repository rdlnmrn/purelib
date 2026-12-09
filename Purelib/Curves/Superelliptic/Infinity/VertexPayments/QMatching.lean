module

public import Purelib.Curves.Superelliptic.Infinity.VertexPayments
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Transport
import Purelib.Curves.Superelliptic.Infinity.Sampling.BranchPayments
import Purelib.Curves.Superelliptic.Infinity.PaidVertices
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.NativeTransport
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeTransport
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# Native indices of a paid source word

The complete q action uses the original source and target indices of
the same stored native transport.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation
open BoundaryPreparation.FrameSources
open SourceComponentSampling (BranchPayments)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

open SourceOccurrences (ReciprocalReflection)
namespace SourceVertexPayments

/-- Read the complete actual endpoint action of this same retained q Transport. -/
@[expose] public def qMatching
    {branch : BranchPayments retained saved.radius} {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
    {bank : Fibres.ParameterBank saved requested}
    (node : SourceVertexPayments saved branch source coordinates sheet initial requested bank) :
    Fin.Bijection bank.degree.val.value bank.degree.val.value :=
  ComponentSampling.PaidVertices.matching saved.radius branch node.values

/-- Read the original source Point's native index in its retained bank degree. -/
public def qSourceIndex
    {branch : BranchPayments retained saved.radius} {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
    {bank : Fibres.ParameterBank saved requested}
    (node : SourceVertexPayments saved branch source coordinates sheet initial requested bank) :
    Fin bank.degree.val.value :=
  node.values.endpoints.val.1.nativeIndex bank.degree.val node.values.endpoints.property

/-- Read the original target Point's native index in the same retained bank degree. -/
public def qTargetIndex
    {branch : BranchPayments retained saved.radius} {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
    {bank : Fibres.ParameterBank saved requested}
    (node : SourceVertexPayments saved branch source coordinates sheet initial requested bank) :
    Fin bank.degree.val.value :=
  node.values.endpoints.val.2.nativeIndex bank.degree.val
    ((node.values.endpoints.val.2.roots.degree_eq node.values.endpoints.val.1.roots).trans
      node.values.endpoints.property)

/-- The source index retains the local position read by the same original physical Point. -/
public theorem qSourceIndex_val
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
    {branch : BranchPayments retained saved.radius} {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
    {bank : Fibres.ParameterBank saved requested}
    (node : SourceVertexPayments saved branch source coordinates sheet initial requested bank) :
    node.qSourceIndex.val = node.values.endpoints.val.1.position.val.2.val := by
  rfl

/-- The target index retains the local position read by the same original physical Point. -/
public theorem qTargetIndex_val
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
    {branch : BranchPayments retained saved.radius} {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
    {bank : Fibres.ParameterBank saved requested}
    (node : SourceVertexPayments saved branch source coordinates sheet initial requested bank) :
    node.qTargetIndex.val = node.values.endpoints.val.2.position.val.2.val := by
  rfl

/-- The saved q action sends its original physical source index to its original target index.

The retained NativeTransport supplies both equalities at its same stored
output index. Reading those scalar fields preserves the original trace,
endpoint Points and matching without constructing another continuation.
-/
public theorem qMatching_forward
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
    {branch : BranchPayments retained saved.radius} {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
    {bank : Fibres.ParameterBank saved requested}
    (node : SourceVertexPayments saved branch source coordinates sheet initial requested bank) :
    node.qMatching.forward node.qSourceIndex = node.qTargetIndex := by
  exact ComponentPoint.NativeTransport.forward
    (ComponentSampling.PaidVertices.transport saved.radius branch node.values)
    (ComponentSampling.PaidVertices.nativeTransport saved.radius branch node.values)

end SourceVertexPayments

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
