module

public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.Primitive
public import Purelib.Integration.Polynomial.Gaussian.Pullback.Signed
import Purelib.Geometry.Rational.Box.Basic

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! The native ordinary host contribution to a finite signed pullback error. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.ClearSheetContinuation
open Purelib.Roots
open Framed (ChartDomains)
open PuncturedFaces

open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Polynomial.Gaussian.Cell.Primitive

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.BoundaryCurve.RefinedEntry

open ParameterPath.SpatialRefinement (FineWords)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
  {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {path : ParameterPath overlaps requested} {polygon : Polygon path}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing} {fineVertices : VertexBank fine}
  {fineIdentified : fineSewing.Vertices fineVertices} {fineMeshes : fineIdentified.Meshes}
  {commonSaved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}

variable {coordinates : CellMeshes.Refinement.Coordinates fine}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
  {ceiling : {value : Fraction.Rational //
    value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
  {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current ordinarySeed : Nat}

variable {models : CellMeshes.Refinement.Coordinates.LeafModels coordinates sources current ordinarySeed}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients} {stage : Nat}

set_option cleanup.letToHave false in
/-- Read the signed pullback error using this exact saved ordinary host and its native clocks.

Both ordinary endpoints and the paid primitive come from the original
child's one stored host. The branch-side readings are supplied scalar values.
-/
@[expose] public def hostPullbackError
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (primitives : CellMeshes.Refinement.Coordinates.LeafPrimitives
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models stage)
    {sourceCoefficient : CoefficientPolynomial} {sourceBox : Geometry.Rational.Box}
    (source : DensePrimitive sourceCoefficient sourceBox)
    (first last tangent reading : Canonical) (width : Fraction.Rational) : Fraction.Rational :=
  let ordinary := (entry.hostPrimitive spatial words primitives).primitive
  signedPullbackError source ordinary first last
    (entry.hostPoint fine spatial words 0) (entry.hostPoint fine spatial words 1) tangent reading width

set_option cleanup.letToHave false in
/-- Evaluate the same paid ordinary host primitive over its original directed endpoint pair. -/
@[expose] public def hostPrimitiveIncrement
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (primitives : CellMeshes.Refinement.Coordinates.LeafPrimitives
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models stage)
    : Canonical :=
  let value := (entry.hostPrimitive spatial words primitives).primitive.value
  value.eval (entry.hostPoint fine spatial words 1) - value.eval (entry.hostPoint fine spatial words 0)

end ParameterPath.Polygon.BoundaryCurve.RefinedEntry

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
