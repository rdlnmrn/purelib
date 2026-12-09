module

public import Purelib.Curves.Superelliptic.Infinity.PaidVertices
import Purelib.Curves.Superelliptic.Infinity.Sampling.BranchPayments
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Transport
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Homotopy
import Purelib.Curves.Superelliptic.Infinity.Sampling.HomotopyRows
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters.Homotopy
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
import Purelib.Curves.Superelliptic.Basic
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# The retained source point of a paid boundary word

The stored homotopy row supplies the original first point and scalar.
The coefficient is read from the same paid word.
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
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power (Frame)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

open SourceOccurrences (ReciprocalReflection)
open SourceOccurrences.ReciprocalChordSampling (HomotopyPayment)

namespace ComponentSampling.PaidVertices

variable {radius : ParameterRadius retained movementStart} {branch : BranchPayments retained radius}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {degree : Nat.Positive.RootDegree}
  {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
    (saved.framed.bank.radius ^ 2)⁻¹ degree}

/-- Read the actual original reciprocal-chord sampling retained before this sheet's point spine. -/
private def chordSampling
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    SourceOccurrences.ReciprocalChordSampling saved.occurrences source
      (saved.framed.bank.radius ^ 2) saved.framed.bank.ambient.normSqBound initial := vertices.chords

/-- Read the same actual homotopy budget and clocks retained beside the q transport. -/
private def homotopy
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    HomotopyPayment vertices.chordSampling degree := vertices.homotopyPayment

/-- Read the original cached reciprocal variation coefficient without another parameter query. -/
public def coefficient
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    ParameterCoefficient (saved := saved) (source := source) := vertices.variation

/-- Read the complete first H-point cache already retained before the source-row fold.

The original q transport and H-row cache are merely projected. This
operation does not call a Point, row, frame, fibre or trace producer.
-/
private def sourcePoint
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    HomotopyPayment.PointFibre vertices.homotopy.budget (((saved.occurrences.get source).point 0)⁻¹) :=
  HomotopyRows.sourcePoint vertices.homotopy (transport radius branch vertices) (homotopyRows radius branch vertices)

/-- Read only the original scalar parameter stored in the same retained H source-point cache.

The complete source PointFibre remains in its original HomotopyRows
owner. This getter projects its actual point value, without preparing a
point/fibre or reconstructing the reciprocal occurrence formula.
-/
public def sourceParameter
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) : Canonical :=
  vertices.sourcePoint.point

/-- The stored scalar source parameter has its same original signed-occurrence readback. -/
public theorem sourceParameter_eq
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    vertices.sourceParameter = ((saved.occurrences.get source).point 0)⁻¹ :=
  vertices.sourcePoint.point_eq

end ComponentSampling.PaidVertices

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
