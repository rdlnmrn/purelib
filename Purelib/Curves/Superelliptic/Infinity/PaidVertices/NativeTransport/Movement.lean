module

public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.NativeTransport
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Points
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeTransport.TraceMovement

/-! # Repay the original native trace of the same signed paid source word -/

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

set_option cleanup.letToHave false in
/-- The exact original complete native trace and its repaid observation floor.

The supplied paid word fixes both native endpoints, its selected root
degree and the same transported and retained Point spine.
-/
@[expose] public def NativeMovement
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget)
    (error : Rational) : Type :=
  let actual : Transport radius branch vertices := transport radius branch vertices
  ComponentPoint.NativeTransport.WithChords.TraceMovement vertices.endpoints.val.1 degree
    (degree_read radius branch vertices) vertices.endpoints.val.2 budget vertices.parameter.val
    (parameter_read radius branch vertices) vertices.word.val
    (targetEntries radius branch vertices) (min budget.bound vertices.native.allowance) actual error

set_option cleanup.letToHave false in
/-- Repay each already retained native comparison of the actual original signed source word.

The exact native transport identity, both endpoints and all original clock
requests remain in the supplied bank. The finite observation stage pays
the desired error for every original native step.
-/
public def prepareNativeMovement
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget)
    (chords : NativeChords radius branch vertices) (error : Rational) (positive : 0 < error) :
    NativeMovement radius branch vertices error :=
  let actual : Transport radius branch vertices := transport radius branch vertices
  let native : NativeTransport radius branch vertices := nativeTransport radius branch vertices
  let allowance := vertices.native.allowance
  ComponentPoint.NativeTransport.WithChords.prepareTraceMovement vertices.endpoints.val.1 degree
    (degree_read radius branch vertices) vertices.endpoints.val.2 budget vertices.parameter.val
    (parameter_read radius branch vertices) vertices.word.val
    (targetEntries radius branch vertices) (min budget.bound allowance) actual native allowance
    requested initial initial requested chords error positive

end PaidVertices
end ComponentSampling
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
